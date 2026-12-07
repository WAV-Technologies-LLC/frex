#!/usr/bin/env python3
"""frex: an IntelliJ-style project tree for Rex.

Shows the directory tree of the session's working directory, colours files by
their git status the way IntelliJ IDEA does, previews files inline, and opens
files (or their diffs) in Rex tabs.

    python3 tree.py [--follow BLOCK_ID] [DIR]

With --follow, the tree tracks that terminal's working directory and re-roots
on the git repository it moves into.
"""
import argparse
import curses
import hashlib
import heapq
import json
import os
import queue
import re
import shutil
import socket
import subprocess
import sys
import tempfile
import threading
import time
from urllib.parse import unquote, urlparse

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import icons  # noqa: E402  (next to this file)
import keys  # noqa: E402
from gitbin import GIT  # noqa: E402

# ---------------------------------------------------------------- git status

ADDED, MODIFIED, RENAMED, UNVERSIONED, IGNORED, CONFLICT, DELETED, DIRTY = range(8)
CONFLICTS = {"DD", "AU", "UD", "UA", "DU", "AA", "UU"}
HIDDEN = {".git", ".DS_Store"}
STATUS_INTERVAL = 2.0


# ---------------------------------------------------------------- settings
# View choices that should outlive the pane, such as hiding ignored files.

def settings_path() -> str:
    base = os.environ.get("XDG_STATE_HOME") or os.path.expanduser("~/.local/state")
    return os.path.join(base, "frex", "settings.json")


def load_settings() -> dict:
    try:
        with open(settings_path()) as f:
            data = json.load(f)
        return data if isinstance(data, dict) else {}
    except (OSError, ValueError):
        return {}


def save_settings(**changes: object):
    data = load_settings()
    data.update(changes)
    path = settings_path()
    try:
        os.makedirs(os.path.dirname(path), exist_ok=True)
        tmp = path + ".tmp"
        with open(tmp, "w") as f:
            json.dump(data, f, indent=2, sort_keys=True)
        os.replace(tmp, path)
    except OSError:
        pass


def git(root: str, *args: str, timeout: float = 10) -> "str | None":
    try:
        r = subprocess.run([GIT, *args], cwd=root, capture_output=True, timeout=timeout)
    except (OSError, subprocess.TimeoutExpired):
        return None
    return r.stdout.decode("utf-8", "replace") if r.returncode == 0 else None


def toplevel(path: str) -> "str | None":
    out = git(path, "rev-parse", "--show-toplevel")
    return out.strip() if out else None


def classify(xy: str) -> int:
    if xy == "??":
        return UNVERSIONED
    if xy == "!!":
        return IGNORED
    if xy in CONFLICTS:
        return CONFLICT
    if xy[0] == "A" or xy[1] == "A":
        return ADDED
    if "D" in xy:
        return DELETED
    if xy[0] in "RC":
        return RENAMED
    return MODIFIED


def base_ref(root: str) -> tuple:
    """The branch to compare with: git config frex.base, else the remote's
    default branch, else main or master. (ref, None), or (None, why not)."""
    def ok(ref: str) -> bool:
        return bool(ref) and git(root, "rev-parse", "--verify", "-q", ref + "^{commit}") is not None

    chosen = (git(root, "config", "--get", "frex.base") or "").strip()
    if chosen:
        return (chosen, None) if ok(chosen) else (None, f"frex.base: no branch '{chosen}'")
    head = (git(root, "symbolic-ref", "-q", "--short", "refs/remotes/origin/HEAD") or "").strip()
    for ref in (head, "main", "master", "origin/main", "origin/master"):
        if ok(ref):
            return ref, None
    return None, "no main or master branch; set one with git config frex.base"


def branch_changes(root: str, base: str) -> tuple:
    """Files changed since the branch left `base`, like a pull request, plus
    uncommitted work: {repo path: xy}, the merge-base, or an error message."""
    mb = (git(root, "merge-base", "HEAD", base) or "").strip()
    if not mb:
        return None, None, f"no common history with {base}"
    out = git(root, "diff", "--name-status", "-z", "-M", "--no-ext-diff", mb, "--")
    if out is None:
        return None, None, f"can't diff against {base}"
    files = {}
    fields = out.split("\0")
    i = 0
    while i + 1 < len(fields):
        code, i = fields[i][:1], i + 1
        if code in "RC":
            i += 1  # the old name; the new one follows
        path, i = fields[i], i + 1
        files[path] = {"A": "A ", "D": "D ", "R": "R ", "C": "A "}.get(code, "M ")
    return files, mb, None


def numstat(root: str, rev: str) -> dict:
    """Lines added and removed per file since `rev`: {repo path: (added, removed)},
    or None for a binary file."""
    out = git(root, "diff", "--numstat", "-z", "-M", "--no-ext-diff", rev, "--")
    stats = {}
    if not out:
        return stats
    fields = out.split("\0")
    i = 0
    while i < len(fields):
        head = fields[i]
        i += 1
        parts = head.split("\t")
        if len(parts) < 3:
            continue
        path = parts[2]
        if not path:  # a rename: the old name, then the new one
            path, i = fields[i + 1] if i + 1 < len(fields) else "", i + 2
        if parts[0] == "-":
            stats[path] = None
        else:
            try:
                stats[path] = (int(parts[0]), int(parts[1]))
            except ValueError:
                continue
    return stats


def count_lines(path: str, limit: int = 1 << 20) -> "tuple | None":
    """(lines, 0) for an untracked text file, None if binary or too large."""
    try:
        if os.path.getsize(path) > limit:
            return None
        with open(path, "rb") as f:
            data = f.read()
    except OSError:
        return None
    if b"\0" in data[:8192]:
        return None
    n = data.count(b"\n") + (1 if data and not data.endswith(b"\n") else 0)
    return n, 0


class Status:
    """One snapshot of `git status` for a repository."""

    def __init__(self, files: "dict | None" = None, dirs: "dict | None" = None, branch: "str | None" = None, is_repo: bool = False):
        self.files = files or {}   # rel path -> (kind, xy)
        self.dirs = dirs or {}     # untracked/ignored dir rel path -> (kind, xy)
        self.branch = branch
        self.is_repo = is_repo
        self.base = None           # branch mode: the branch compared with
        self.merge_base = None     # ... and the commit compared with
        self.base_error = None     # branch mode asked for but impossible: why
        self.lines = {}            # rel path -> (added, removed), or None if binary
        self.dirty = set()         # dirs containing non-ignored changes
        for rel, (kind, _) in list(self.files.items()) + list(self.dirs.items()):
            if kind == IGNORED:
                continue
            parts = rel.split("/")[:-1]
            for i in range(1, len(parts) + 1):
                self.dirty.add("/".join(parts[:i]))

    @classmethod
    def load(cls, root: str, branch_mode: bool = False) -> "Status":
        out = git(root, "status", "--porcelain=v1", "-z", "--ignored", "--untracked-files=normal")
        if out is None:
            return cls()
        # git reports paths from the repository root; the tree may show a subfolder.
        prefix = (git(root, "rev-parse", "--show-prefix") or "").strip()
        entries = {}
        fields = out.split("\0")
        i = 0
        while i < len(fields):
            entry = fields[i]
            i += 1
            if len(entry) < 4:
                continue
            xy, path = entry[:2], entry[3:]
            if xy[0] in "RC":
                i += 1  # skip the rename source
            entries[path] = xy
        base = mb = error = None
        if branch_mode:
            base, error = base_ref(root)
            changed = None
            if base:
                changed, mb, error = branch_changes(root, base)
            if changed is not None:
                # The branch's changes, plus what git status alone knows about:
                # untracked, ignored, and conflicted files.
                keep = {p: xy for p, xy in entries.items() if xy in ("??", "!!") or xy in CONFLICTS}
                entries = {**changed, **keep}
        files, dirs = {}, {}
        for path, xy in entries.items():
            if not path.startswith(prefix):
                continue
            path = path[len(prefix):]
            if not path:
                continue
            if path.endswith("/"):
                dirs[path.rstrip("/")] = (classify(xy), xy)
            else:
                files[path] = (classify(xy), xy)
        branch = (git(root, "branch", "--show-current") or "").strip()
        if not branch:
            sha = (git(root, "rev-parse", "--short", "HEAD") or "").strip()
            branch = f"({sha or 'no commits'})"
        st = cls(files, dirs, branch, True)
        if mb:
            st.base, st.merge_base = base, mb
        st.base_error = error
        rev = mb or ("HEAD" if git(root, "rev-parse", "--verify", "-q", "HEAD") is not None else None)
        stats = numstat(root, rev) if rev else {}
        for path, stat in stats.items():
            if path.startswith(prefix) and path[len(prefix):] in files:
                st.lines[path[len(prefix):]] = stat
        for rel, (kind, _) in files.items():
            if kind == UNVERSIONED:
                st.lines[rel] = count_lines(os.path.join(root, rel))
        return st

    def of(self, rel: str, is_dir: bool) -> tuple:
        """Status of a path: (kind, code) or (None, '')."""
        if rel in self.files:
            return self.files[rel]
        probe = rel
        while True:
            if probe in self.dirs:
                kind, xy = self.dirs[probe]
                return kind, (xy if probe == rel else "")
            if "/" not in probe:
                break
            probe = probe.rsplit("/", 1)[0]
        if is_dir and rel in self.dirty:
            return DIRTY, ""
        return None, ""

    def counts(self) -> dict:
        c = {}
        for kind, _ in list(self.files.values()) + list(self.dirs.values()):
            c[kind] = c.get(kind, 0) + 1
        return c


# ---------------------------------------------------------------- tree model


class Row:
    __slots__ = ("path", "rel", "depth", "is_dir", "deleted")

    def __init__(self, path: str, rel: str, depth: int, is_dir: bool, deleted: bool = False):
        self.path, self.rel, self.depth, self.is_dir, self.deleted = path, rel, depth, is_dir, deleted


class Tree:
    def __init__(self, root: str):
        self.set_root(root)
        self.status = Status()
        self.show_ignored = True
        self.changes_only = False
        self.branch_mode = False  # compare with the base branch instead of HEAD

    def set_root(self, root: str):
        self.root = os.path.realpath(root)
        self.expanded = {""}
        self.cache = {}

    def rel(self, path: str) -> str:
        r = os.path.relpath(path, self.root)
        return "" if r == "." else r.replace(os.sep, "/")

    def listdir(self, rel: str) -> list:
        if rel in self.cache:
            return self.cache[rel]
        full = os.path.join(self.root, rel)
        entries = []
        try:
            with os.scandir(full) as it:
                for e in it:
                    if e.name in HIDDEN:
                        continue
                    try:
                        is_dir = e.is_dir()
                    except OSError:
                        is_dir = False
                    entries.append((e.name, is_dir, False))
        except OSError:
            pass
        # Deleted-but-uncommitted files live only in git: show them too.
        present = {n for n, _, _ in entries}
        prefix = rel + "/" if rel else ""
        for path, (kind, _) in self.status.files.items():
            if kind == DELETED and path.startswith(prefix):
                rest = path[len(prefix):]
                name = rest.split("/", 1)[0]
                if name not in present:
                    entries.append((name, "/" in rest, "/" not in rest))
                    present.add(name)
        entries.sort(key=lambda t: (not t[1], t[0].lower()))
        self.cache[rel] = entries
        return entries

    def visible(self, rel: str, is_dir: bool) -> bool:
        kind, _ = self.status.of(rel, is_dir)
        if kind == IGNORED and not self.show_ignored:
            return False
        if self.changes_only:
            return kind not in (None, IGNORED)
        return True

    def rows(self) -> list:
        out = []

        def walk(rel: str, depth: int):
            for name, is_dir, deleted in self.listdir(rel):
                child = f"{rel}/{name}" if rel else name
                if not self.visible(child, is_dir):
                    continue
                out.append(Row(os.path.join(self.root, child), child, depth, is_dir, deleted))
                if is_dir and self.is_open(child):
                    walk(child, depth + 1)

        walk("", 0)
        return out

    def is_open(self, rel: str) -> bool:
        if rel in self.expanded:
            return True
        # In "changes only" mode, directories holding changes open by themselves.
        return self.changes_only and rel in self.status.dirty

    def reveal(self, rel: str):
        parts = rel.split("/") if rel else []
        for i in range(1, len(parts) + 1):
            self.expanded.add("/".join(parts[:i]))


# ---------------------------------------------------------------- go to file

FIND_SKIP = {".git", "node_modules", ".venv", "venv", "__pycache__", ".idea", ".gradle", ".next",
             "target", "build", "dist"}
FIND_LIMIT = 200000   # files indexed outside git
FIND_SHOWN = 300      # results kept per query
BOUNDARY = "/_-. "


def list_files(root: str) -> list:
    """Every file under `root`, relative to it: git's view (tracked and untracked,
    not ignored) in a repository, otherwise a walk that skips the usual heavy dirs."""
    try:
        r = subprocess.run([GIT, "ls-files", "-z", "--cached", "--others", "--exclude-standard"],
                           cwd=root, capture_output=True, timeout=30)
        if r.returncode == 0:
            return sorted({p for p in r.stdout.decode("utf-8", "replace").split("\0") if p})
    except (OSError, subprocess.TimeoutExpired):
        pass
    out = []
    for d, dirs, files in os.walk(root):
        dirs[:] = sorted(x for x in dirs if x not in FIND_SKIP and x not in HIDDEN)
        rel = os.path.relpath(d, root)
        rel = "" if rel == "." else rel.replace(os.sep, "/") + "/"
        out += [rel + f for f in files if f not in HIDDEN]
        if len(out) > FIND_LIMIT:
            break
    return sorted(out)


def fuzzy(query: str, path: str, lp: "str | None" = None) -> "tuple | None":
    """Match lowercase `query` against `path` like IntelliJ's Go to File.

    Returns (score, positions of the matched characters) or None. Letters may
    skip ahead ("kdomday" finds kernel/.../domain/Day.java); matches in the file
    name, at word starts and in runs score higher, and shorter paths win ties.
    """
    lp = lp or path.lower()
    name_at = lp.rfind("/") + 1
    name = lp[name_at:]
    k = name.find(query)
    if k >= 0:  # all in the file name, in one piece
        pos = list(range(name_at + k, name_at + k + len(query)))
    else:
        k = lp.find(query)
        if k >= 0:
            pos = list(range(k, k + len(query)))
        else:  # scattered: match from the end, so letters land in the file name
            pos, j = [], len(lp)
            for ch in reversed(query):
                j = lp.rfind(ch, 0, j)
                if j < 0:
                    return None
                pos.append(j)
            pos.reverse()
    score, prev = 0.0, -2
    for p in pos:
        s = 1
        if p == prev + 1:
            s += 5
        if p == 0 or lp[p - 1] in BOUNDARY or path[p].isupper() and path[p - 1].islower():
            s += 4
        if p >= name_at:
            s += 2
        score += s
        prev = p
    if name.startswith(query):
        score += 25
    elif k >= 0 and pos[0] >= name_at:
        score += 12
    return score - len(path) * 0.05 - path.count("/") * 0.5, pos


def parse_query(text: str) -> tuple:
    """'Foo.java:42' -> ('foo.java', 42)."""
    text = text.strip()
    m = re.match(r"^(.*?):(\d+)$", text)
    if m:
        return m.group(1).lower(), int(m.group(2))
    return text.lower(), None


# ---------------------------------------------------------------- rex glue


def viewer_socket(block_id: str) -> str:
    """Where the viewer in `block_id` listens. Must match viewer.py."""
    digest = hashlib.sha1(block_id.encode()).hexdigest()[:12]
    return os.path.join(tempfile.gettempdir(), f"frex-{digest}.sock")


def tree_socket(block_id: str) -> str:
    """Where the tree in `block_id` listens for the viewer. Must match viewer.py."""
    digest = hashlib.sha1(block_id.encode()).hexdigest()[:12]
    return os.path.join(tempfile.gettempdir(), f"frex-tree-{digest}.sock")


def serve(path: str, out: queue.Queue):
    """Accept one JSON message per connection on `path` and queue it."""
    try:
        os.unlink(path)
    except FileNotFoundError:
        pass
    srv = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
    try:
        srv.bind(path)
        os.chmod(path, 0o600)
        srv.listen(8)
    except OSError:
        return
    while True:
        conn, _ = srv.accept()
        with conn:
            data = b""
            while not data.endswith(b"\n"):
                chunk = conn.recv(65536)
                if not chunk:
                    break
                data += chunk
            try:
                out.put(json.loads(data))
            except ValueError:
                pass


VIEWER_HEIGHT = 0.65  # share of the terminal's column the viewer takes


class Viewer:
    """The tabbed viewer pane (viewer.py) in this Rex tab.

    Any pane labelled "Viewer" in the same Rex tab is used, whoever started
    it; a new one is started only when the tab has none.
    """

    LABEL = "Viewer"

    def __init__(self, anchor: "str | None"):
        self.bin = shutil.which("rex")
        self.anchor = anchor
        self.me = os.environ.get("REX_BLOCK")
        self.script = os.path.join(os.path.dirname(os.path.abspath(__file__)), "viewer.py")

    def blocks(self) -> list:
        r = subprocess.run([self.bin, "block", "ls", "--json"], capture_output=True)
        try:
            d = json.loads(r.stdout)
        except ValueError:
            return []
        return d.get("blocks", []) if isinstance(d, dict) else d

    def find(self) -> tuple:
        """Return (viewer block or None, our window, anchor if it is in our window)."""
        blocks = self.blocks()
        win = next((b.get("window_id") for b in blocks if b.get("block_id") == self.me), None)
        here = [b for b in blocks if b.get("window_id") == win and b.get("placement", "placed") == "placed"]
        viewer = next((b["block_id"] for b in here if b.get("label") == self.LABEL), None)
        anchor = self.anchor if any(b["block_id"] == self.anchor for b in here) else None
        return viewer, anchor

    @staticmethod
    def _send(path: str, data: bytes) -> bool:
        s = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
        try:
            s.connect(path)
            s.sendall(data)
            return True
        except OSError:
            return False
        finally:
            s.close()

    def _send_wait(self, path: str, data: bytes, seconds: float) -> bool:
        deadline = time.time() + seconds
        while not self._send(path, data):
            if time.time() > deadline:
                return False
            time.sleep(0.1)
        return True

    def send(self, msg: dict) -> "str | None":
        if not self.bin or not self.me:
            return "not running inside Rex"
        data = (json.dumps(msg) + "\n").encode()
        viewer, anchor = self.find()
        if viewer:  # reuse the tab's viewer; it may still be starting
            if self._send_wait(viewer_socket(viewer), data, 3):
                return None
            return "the Viewer pane isn't responding: close it and try again"
        block, err = self.start(anchor)
        if err:
            return err
        if not self._send_wait(viewer_socket(block), data, 5):
            return "viewer did not start"
        return None

    def notify(self, msg: dict):
        """Send to the tab's viewer if there is one; never start one for this."""
        if not self.bin or not self.me:
            return
        viewer, _ = self.find()
        if viewer:
            self._send_wait(viewer_socket(viewer), (json.dumps(msg) + "\n").encode(), 1)

    def start(self, anchor: "str | None") -> tuple:
        # The installer's venv (with Pygments) sits at the checkout's root.
        here = os.path.dirname(self.script)
        venvs = [os.path.join(d, ".venv", "bin", "python") for d in (here, os.path.dirname(here))]
        python = next((v for v in venvs if os.access(v, os.X_OK)), sys.executable)
        cmd = [python, self.script]
        places = []
        if anchor:  # editor area above the terminal, like IntelliJ
            pct = round(VIEWER_HEIGHT * 100)
            places.append((["-b", anchor, "--split", "above", "--ratio", str(pct)],
                           ["--height", str(VIEWER_HEIGHT)]))
        # Otherwise beside the tree, on the side away from the tab's edge.
        away = "left" if load_settings().get("tree_side") == "right" else "right"
        places.append((["-b", self.me, "--split", away, "--ratio", "70"], []))
        err = "nowhere to place the viewer"
        for opts, extra in places:
            # Passed with env(1), as lua/frex.lua does for the tree: not every
            # Rex has `rex run --env`.
            env = []
            if os.environ.get("FREX_KEYLOG"):  # debugging
                env.append("FREX_KEYLOG=" + os.environ["FREX_KEYLOG"])
            if not icons.enabled():
                env.append("FREX_ICONS=0")
            if os.environ.get("FREX_EXTERNAL_EDITOR") == "1":
                env.append("FREX_EXTERNAL_EDITOR=1")
            if env:
                env.insert(0, "env")
            r = subprocess.run([self.bin, "run", "--json", "--focus=false", "--label", self.LABEL,
                                *opts, "--", *env, *cmd, *extra], capture_output=True)
            if r.returncode == 0:
                try:
                    return json.loads(r.stdout)["block_ids"][0], None
                except (ValueError, KeyError, IndexError):
                    return None, "unexpected reply from rex run"
            err = r.stderr.decode(errors="replace").strip() or "rex run failed"
        return None, err


KIND_NAMES = {0: "added", 1: "modified", 2: "modified", 3: "unversioned", 4: "ignored",
              5: "conflict", 6: "deleted", 7: "modified"}


def follow_events(block_id: str, out: queue.Queue):
    """Feed the working directory of `block_id` into `out` as it changes."""
    rex = shutil.which("rex")
    if not rex:
        return
    try:
        p = subprocess.Popen([rex, "events", "-s", block_id, "--json"],
                             stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True)
    except OSError:
        return
    for line in p.stdout:
        try:
            ev = json.loads(line)["payload"]["event"]
        except (ValueError, KeyError, TypeError):
            continue
        payload = ev.get("payload") or {}
        if ev.get("type") == "block_closed" and payload.get("block_id") == block_id:
            out.put(None)
            break
        if ev.get("type") != "block_event" or payload.get("block_id") != block_id:
            continue
        name, data = payload.get("name"), payload.get("payload") or {}
        cwd = None
        if name == "pwd_changed" and data.get("pwd"):
            cwd = unquote(urlparse(data["pwd"]).path)
        elif name == "process_changed":
            cwd = (data.get("foreground") or {}).get("cwd")
        if cwd:
            out.put(cwd)
    p.kill()


def initial_cwd(block_id: str) -> "str | None":
    """Ask Rex where the followed terminal currently is."""
    rex = shutil.which("rex")
    if not rex:
        return None
    code = ('local r = rex.block.call("com.superlogical.terminal", "process", '
            '{block_id = rex.args.b}) return r and r.foreground and r.foreground.cwd')
    r = subprocess.run([rex, "do", "-e", code, f"b={block_id}", "--json"], capture_output=True, text=True)
    try:
        return json.loads(r.stdout) or None
    except ValueError:
        return None


def diff_argv(tree: "Tree", row: "Row") -> list:
    kind, _ = tree.status.of(row.rel, False)
    if kind == UNVERSIONED:
        return [GIT, "diff", "--no-index", "--color=always", "--", "/dev/null", row.rel]
    if tree.branch_mode and tree.status.merge_base:
        return [GIT, "diff", "--color=always", "-M", tree.status.merge_base, "--", row.rel]
    has_head = git(tree.root, "rev-parse", "--verify", "-q", "HEAD") is not None
    return [GIT, "diff", "--color=always", *(["HEAD"] if has_head else ["--cached"]), "--", row.rel]


class CodeWatch:
    """Notices when this script is updated on disk, so it can restart itself.

    Waits until the file has been still for a second and compiles, so a
    half-saved or broken edit never takes the pane down.
    """

    def __init__(self):
        self.path = os.path.abspath(__file__)
        self.stamp = self._stamp()
        self.next = 0

    def _stamp(self) -> "int | None":
        try:
            return os.stat(self.path).st_mtime_ns
        except OSError:
            return None

    def ready(self) -> bool:
        if time.time() < self.next:
            return False
        self.next = time.time() + 2
        stamp = self._stamp()
        if stamp is None or stamp == self.stamp or time.time() - stamp / 1e9 < 1:
            return False
        try:
            with open(self.path) as f:
                compile(f.read(), self.path, "exec")
        except (SyntaxError, ValueError, OSError):
            self.stamp = stamp  # broken: wait for the next save
            return False
        return True


# ---------------------------------------------------------------- width

# Reads, and with r > 0 sets, the share of the tab the tree in block b takes,
# on whichever side of its split it is (side: "left" or "right").
TREE_WIDTH = """
local me, want = rex.args.b, rex.args.r
local function first(n) if n.block_id then return n.block_id end return first(n.split.before) end
local function find(n)
  if not n or not n.split then return nil end
  local s = n.split
  if s.direction == "horizontal" then
    if s.before.block_id == me then return s, "left" end
    if s.after.block_id == me then return s, "right" end
  end
  local f, side = find(s.before)
  if f then return f, side end
  return find(s.after)
end
for _, w in ipairs(rex.session.view{}.windows or {}) do
  for _, l in ipairs(w.layers or {}) do
    local s, side = find(l.layout)
    if s then
      local share = side == "left" and (s.ratio or 0) or 1 - (s.ratio or 0)
      if want <= 0 or math.abs(share - want) < 0.02 then return { ratio = share, side = side } end
      if side == "left" then
        rex.session.resize_pane{ direction = "horizontal", before_block_id = me,
                                 after_block_id = first(s.after), ratio = want }
      else
        rex.session.resize_pane{ direction = "horizontal", before_block_id = first(s.before),
                                 after_block_id = me, ratio = 1 - want }
      end
      return { ratio = want, side = side, set = true }
    end
  end
end
"""


class Width:
    """Keeps the tree at the width you last gave it.

    Rex's app lays out a split it didn't make itself at 50/50 when it first
    draws it, whatever ratio was asked for, so right after starting the tree
    re-applies its width until the layout settles. After that it watches:
    when you resize the pane, it saves the new share for the next tree.
    """

    def __init__(self, me: "str | None", want: float, fixing: bool = True):
        self.me, self.want = me, want
        self.rex = shutil.which("rex")
        self.fixing = bool(me and self.rex and fixing)
        self.start = self.last_set = time.time()
        self.next_check = 0
        self.checks = 0
        self.side = None
        self.resized_at = None
        # After a self-restart the first reading is just where the pane is,
        # not something you chose: only changes after it are saved.
        self.baseline = not fixing

    def call(self, ratio: float) -> dict:
        try:
            r = subprocess.run([self.rex, "do", "-e", TREE_WIDTH, f"b={self.me}", f"r={ratio}", "--json"],
                               capture_output=True, text=True, timeout=3)
            res = json.loads(r.stdout) or {}
        except (OSError, subprocess.TimeoutExpired, ValueError):
            return {}
        return res if isinstance(res, dict) else {}

    def read(self) -> "float | None":
        """The tree's share of the tab, or None when it just changed sides."""
        res = self.call(0)
        side = res.get("side")
        if side in ("left", "right") and side != self.side:
            moved = self.side is not None
            self.side = side
            # You moved the tree to the other side (Move Pane): the next one opens there.
            if side != load_settings().get("tree_side", "left"):
                save_settings(tree_side=side)
            if moved:
                # Moving swaps the panes and keeps the split, so the tree has the
                # other pane's width now. It keeps its own.
                self.call(self.want)
                return None
        return res.get("ratio")

    def resized(self):
        self.resized_at = time.time()

    def tick(self):
        if not (self.me and self.rex):
            return
        now = time.time()
        if self.fixing:
            if now >= self.next_check or self.resized_at:
                self.resized_at, self.next_check = None, now + 1
                ratio = self.read()
                if isinstance(ratio, (int, float)) and abs(ratio - self.want) >= 0.02:
                    if self.checks == 0 or abs(ratio - 0.5) < 0.03:
                        # The width it was opened at, or the app's 50/50 first draw: ours wins.
                        self.call(self.want)
                        self.last_set = now
                    elif 0.05 <= ratio <= 0.95:
                        # Neither: you resized it (the shortcut, say). Yours wins.
                        self.want, self.fixing = ratio, False
                        save_settings(tree_width=round(ratio, 3))
                        return
                self.checks += 1
            # Done once the width has held for 2 seconds (at least 4 after starting),
            # and in any case after 6, so a layout that never quite settles (the app
            # rounds to whole columns) can't keep undoing your resizes.
            if now > min(self.start + 6, max(self.start + 4, self.last_set + 2)):
                self.fixing = False
            return
        # A resize signal (you dragged the divider, or used the wider/narrower
        # keys) is the quick way to notice; a check every 5 seconds catches
        # the rest, such as a pane resized while its tab wasn't on screen.
        due = self.resized_at and now - self.resized_at > 0.8  # you're done dragging
        if due or now >= self.next_check:
            self.resized_at, self.next_check = None, now + 5
            ratio = self.read()
            if self.baseline and isinstance(ratio, (int, float)):
                self.want, self.baseline = ratio, False
                return
            # 1.5% of slack: the app rounds widths to whole columns, and saving
            # each rounding would make the width creep with every reopen.
            if isinstance(ratio, (int, float)) and 0.05 <= ratio <= 0.95 and abs(ratio - self.want) >= 0.015:
                self.want = ratio
                save_settings(tree_width=round(ratio, 3))


# ---------------------------------------------------------------- UI

# kind -> (256-colour, 8-colour fallback); after IntelliJ's Darcula scheme
PALETTE = {
    ADDED: (71, curses.COLOR_GREEN),
    MODIFIED: (68, curses.COLOR_BLUE),
    RENAMED: (68, curses.COLOR_BLUE),
    DIRTY: (68, curses.COLOR_BLUE),
    UNVERSIONED: (167, curses.COLOR_RED),
    IGNORED: (100, curses.COLOR_YELLOW),
    CONFLICT: (203, curses.COLOR_MAGENTA),
    DELETED: (245, curses.COLOR_WHITE),
}
DIM, HEAD, DIFF_ADD, DIFF_DEL, DIFF_HUNK = 20, 21, 22, 23, 24

LEGEND = [
    (ADDED, "added"), (MODIFIED, "modified"), (UNVERSIONED, "unversioned"),
    (DELETED, "deleted"), (CONFLICT, "conflict"), (IGNORED, "ignored"),
    (DIRTY, "contains changes"),
]


CURSES_NAMES = {
    10: "enter", 13: "enter", curses.KEY_ENTER: "enter", 32: "space", 9: "tab",
    curses.KEY_BTAB: "shift+tab", 27: "esc", 127: "backspace", 8: "backspace",
    curses.KEY_BACKSPACE: "backspace", curses.KEY_DC: "delete", curses.KEY_UP: "up",
    curses.KEY_DOWN: "down", curses.KEY_LEFT: "left", curses.KEY_RIGHT: "right",
    curses.KEY_HOME: "home", curses.KEY_END: "end", curses.KEY_PPAGE: "pgup",
    curses.KEY_NPAGE: "pgdn", **{curses.KEY_F0 + n: f"f{n}" for n in range(1, 13)},
}


def key_name(key: int) -> "str | None":
    """A curses key code as keys.conf names it."""
    if key in CURSES_NAMES:
        return CURSES_NAMES[key]
    if 1 <= key <= 26:
        return "ctrl+" + chr(key + 96)
    if 32 < key < 127:
        return chr(key)
    return None


class App:
    def __init__(self, scr: "curses.window", root: str, follow: "str | None"):
        self.scr = scr
        self.tree = Tree(root)
        self.tree.show_ignored = load_settings().get("show_ignored", True)
        self.line_counts = load_settings().get("line_counts", True)
        self.viewer = Viewer(follow)
        self.rows = []
        self.sel = 0
        self.top = 0
        self.preview = False
        self.preview_diff = False
        self.preview_scroll = 0
        self.preview_cache = (None, None, [])
        self.help = False
        self.keys = keys.KeyMap("tree")
        self.msg = self.keys.errors[0] if self.keys.errors else ""
        self.msg_at = time.time()
        self.last_click = (None, 0)
        self.show_icons = icons.enabled()
        self.finder = None     # the Go to File prompt while it's open
        self.files = (None, 0.0, [])  # (root, when, relative paths) for it
        self.files_q = queue.Queue()
        self.follow = follow
        self.following = bool(follow)
        self.cwds = queue.Queue()
        self.status_q = queue.Queue()
        self.width = Width(None, 0.25, fixing=False)  # main() puts the real one in
        self.inbox = queue.Queue()  # from the viewer: tabs it switched to
        if self.viewer.me:
            self.sock = tree_socket(self.viewer.me)
            threading.Thread(target=serve, args=(self.sock, self.inbox), daemon=True).start()
        self.sent_base = (None, None)  # what the viewer was last told to compare with
        self.changes_before_branch = False  # the c filter before b turned it on
        self.status_wake = threading.Event()
        self.next_listing = 0
        self.code = CodeWatch()
        threading.Thread(target=self.status_loop, daemon=True).start()
        if follow:
            threading.Thread(target=follow_events, args=(follow, self.cwds), daemon=True).start()
        self.init_curses()

    # -- background status -------------------------------------------------

    def status_loop(self):
        while True:
            root, mode = self.tree.root, self.tree.branch_mode
            self.status_q.put((root, mode, Status.load(root, mode)))
            self.status_wake.wait(STATUS_INTERVAL)
            self.status_wake.clear()

    def refresh_status(self):
        self.status_wake.set()

    # -- curses setup ------------------------------------------------------

    def init_curses(self):
        curses.curs_set(0)
        curses.mousemask(curses.ALL_MOUSE_EVENTS | curses.REPORT_MOUSE_POSITION)
        curses.mouseinterval(0)
        self.scr.timeout(150)
        self.attr = {}
        if not curses.has_colors():
            return
        curses.start_color()
        curses.use_default_colors()
        rich = curses.COLORS >= 256
        for i, (kind, (c256, c8)) in enumerate(PALETTE.items(), start=1):
            curses.init_pair(i, c256 if rich else c8, -1)
            self.attr[kind] = curses.color_pair(i)
        extra = {DIM: (244, curses.COLOR_WHITE), HEAD: (110, curses.COLOR_CYAN),
                 DIFF_ADD: (71, curses.COLOR_GREEN), DIFF_DEL: (167, curses.COLOR_RED),
                 DIFF_HUNK: (110, curses.COLOR_CYAN)}
        for n, (c256, c8) in extra.items():
            curses.init_pair(n, c256 if rich else c8, -1)
            self.attr[n] = curses.color_pair(n)
        self.attr[DIM] |= curses.A_DIM if not rich else 0
        self.attr[CONFLICT] |= curses.A_BOLD
        self.rich = rich
        self.icon_pairs = {}
        # curses only knows the 256 numbered colours, and themes redefine
        # those, so on a truecolor terminal the icons are repainted in their
        # exact RGB after each refresh (see paint_icons).
        self.truecolor = rich and os.environ.get("COLORTERM") in ("truecolor", "24bit")
        self.overlay = []

    def icon(self, name: str, is_dir: bool = False, is_open: bool = False) -> tuple:
        """(glyph + space, attr) for a row, or ("", 0) with icons off."""
        if not self.show_icons:
            return "", 0
        glyph, rgb = icons.icon_for(name, is_dir, is_open)
        if not self.rich:
            return glyph + " ", 0
        self.icon_rgb = rgb
        color = icons.xterm256(rgb)  # the fallback, and what curses believes
        pair = self.icon_pairs.get(color)
        if pair is None and len(self.icon_pairs) < 40:
            n = 40 + len(self.icon_pairs)
            curses.init_pair(n, color, -1)
            pair = self.icon_pairs[color] = curses.color_pair(n)
        return glyph + " ", pair or 0

    def exact_icon(self, y: int, x: int, glyph: str, limit: int):
        """Queue an icon to be repainted in its exact colour after refresh."""
        if self.truecolor and glyph and x < limit:
            self.overlay.append((y, x, glyph[0], self.icon_rgb))

    def paint_icons(self):
        """Repaint queued icons in 24-bit colour, behind curses' back.

        curses keeps the rounded colour in its own model and only rewrites a
        cell when its content changes, so the exact colour stays until then,
        and gets painted again after that refresh. DECSC/DECRC keep curses'
        cursor and attributes as they were.
        """
        if not self.overlay:
            return
        out = ["\x1b7"]
        for y, x, ch, (r, g, b) in self.overlay:
            out.append(f"\x1b[{y + 1};{x + 1}H\x1b[0;38;2;{r};{g};{b}m{ch}")
        out.append("\x1b8")
        sys.stdout.write("".join(out))
        sys.stdout.flush()

    # -- helpers -----------------------------------------------------------

    def say(self, text: str):
        self.msg, self.msg_at = text, time.time()

    def put(self, y: int, x: int, text: str, attr: int = 0, width: "int | None" = None):
        h, w = self.scr.getmaxyx()
        if y < 0 or y >= h or x >= w:
            return
        width = min(width if width is not None else w - x, w - x)
        if width <= 0:
            return
        try:
            self.scr.addnstr(y, x, text, width, attr)
        except curses.error:
            pass

    def current(self) -> "Row | None":
        return self.rows[self.sel] if 0 <= self.sel < len(self.rows) else None

    def rebuild(self, keep: "str | None" = None):
        keep = keep or (self.current().rel if self.current() else None)
        self.rows = self.tree.rows()
        if keep is not None:
            for i, r in enumerate(self.rows):
                if r.rel == keep:
                    self.sel = i
                    break
        self.sel = max(0, min(self.sel, len(self.rows) - 1))

    def reroot(self, path: str, reveal: "str | None" = None):
        path = os.path.realpath(path)
        root = toplevel(path) or path
        if root != self.tree.root:
            self.tree.set_root(root)
            self.tree.status = Status()
            self.sel = self.top = 0
            self.refresh_status()
        target = None
        if reveal and (reveal == self.tree.root or reveal.startswith(self.tree.root + os.sep)):
            target = self.tree.rel(reveal)
            self.tree.reveal(target)
        self.rebuild(keep=target)

    # -- actions -----------------------------------------------------------

    def activate(self, row: "Row"):
        if row.is_dir:
            self.toggle(row)
        else:
            self.open_file(row)

    def toggle(self, row: "Row", state: "bool | None" = None):
        open_ = self.tree.is_open(row.rel)
        if state is None:
            state = not open_
        if state:
            self.tree.expanded.add(row.rel)
        else:
            self.tree.expanded.discard(row.rel)
        self.rebuild(keep=row.rel)

    def send_to_viewer(self, row: "Row", op: str = "open", mode: str = "view", focus: bool = True, line: "int | None" = None) -> None:
        if row.is_dir:
            return
        kind, _ = self.tree.status.of(row.rel, False)
        changed = kind not in (None, IGNORED)
        if row.deleted:
            mode = "diff"
        if mode == "diff" and not changed:
            return self.say("no changes")
        diff = [a for a in diff_argv(self.tree, row) if a != "--color=always"] if changed else None
        rev, rev_name = self.compare_with()
        err = self.viewer.send({"op": op, "path": row.path, "cwd": self.tree.root, "mode": mode,
                                "kind": KIND_NAMES.get(kind), "diff": diff, "focus": focus,
                                "line": line, "rev": rev, "rev_name": rev_name,
                                "tree": self.viewer.me})
        if err:
            self.say(err)

    def open_file(self, row: "Row", focus: bool = True):
        self.send_to_viewer(row, focus=focus)

    def edit_file(self, row: "Row"):
        if not row.deleted:
            self.send_to_viewer(row, op="edit")

    def show_diff(self, row: "Row"):
        self.send_to_viewer(row, mode="diff")

    def compare_with(self) -> tuple:
        """(revision, label) the viewer compares with: (None, None) means HEAD."""
        st = self.tree.status
        if self.tree.branch_mode and st.merge_base:
            return st.merge_base, st.base.split("/", 1)[-1] if st.base.startswith("origin/") else st.base
        return None, None

    def tell_viewer_base(self):
        """When the comparison point changes, move the viewer's open files to it."""
        rev, name = self.compare_with()
        if (rev, self.tree.root) == self.sent_base:
            return
        self.sent_base = (rev, self.tree.root)
        files = {os.path.join(self.tree.root, rel): KIND_NAMES.get(kind)
                 for rel, (kind, _) in self.tree.status.files.items() if kind != IGNORED}
        self.viewer.notify({"op": "base", "root": self.tree.root, "rev": rev, "rev_name": name,
                            "files": files if len(files) <= 5000 else None})

    def reveal_path(self, path: str):
        """The viewer switched to `path`: open its folders and select it, like
        IntelliJ's autoscroll from source. Filters stay as they are."""
        if self.finder is not None:
            return
        rel = self.tree.rel(os.path.realpath(path))
        if rel.startswith(".."):
            return  # not under this tree's root
        self.tree.reveal(os.path.dirname(rel))
        self.rebuild(keep=rel)

    def toggle_branch(self):
        """Compare with the base branch (what a pull request would contain), or
        back with HEAD. Turning it on also shows changed files only."""
        self.tree.branch_mode = not self.tree.branch_mode
        if self.tree.branch_mode:
            self.changes_before_branch = self.tree.changes_only
            self.tree.changes_only = True
            self.say("comparing with the base branch")
        else:
            # Back to the tree as it was before b: the whole tree, unless c was on.
            self.tree.changes_only = self.changes_before_branch
            self.say("comparing with HEAD")
        self.rebuild()
        self.preview_cache = (None, None, [])
        self.refresh_status()

    # -- main loop ---------------------------------------------------------

    def run(self):
        self.rebuild()
        while True:
            self.poll()
            self.draw()
            key = self.scr.getch()
            if key == -1:
                continue
            if self.help:
                self.help = False
                continue
            if self.handle(key) is False:
                return

    def restart(self):
        """Run the new version of this file, keeping the tree as it is."""
        row = self.current()
        state = {"root": self.tree.root, "expanded": sorted(self.tree.expanded),
                 "sel": row.rel if row else None, "following": self.following,
                 "changes_only": self.tree.changes_only, "show_ignored": self.tree.show_ignored,
                 "branch_mode": self.tree.branch_mode, "changes_before_branch": self.changes_before_branch,
                 "preview": self.preview, "preview_diff": self.preview_diff}
        fd, path = tempfile.mkstemp(prefix="frex-tree-", suffix=".json")
        with os.fdopen(fd, "w") as f:
            json.dump(state, f)
        curses.endwin()
        argv = [sys.executable, os.path.abspath(__file__)]
        if self.follow:
            argv += ["--follow", self.follow]
        os.execv(sys.executable, argv + ["--restore", path, self.tree.root])

    def restore(self, state: dict):
        self.tree.expanded = set(state.get("expanded", [""])) | {""}
        self.following = state.get("following", self.following)
        self.tree.changes_only = state.get("changes_only", False)
        self.tree.branch_mode = state.get("branch_mode", False)
        self.changes_before_branch = state.get("changes_before_branch", False)
        self.tree.show_ignored = state.get("show_ignored", True)
        self.preview = state.get("preview", False)
        self.preview_diff = state.get("preview_diff", False)
        self.rebuild(keep=state.get("sel"))

    def poll(self):
        if self.code.ready():
            self.restart()
        self.width.tick()
        while True:
            try:
                msg = self.inbox.get_nowait()
            except queue.Empty:
                break
            if msg.get("op") == "reveal" and msg.get("path"):
                self.reveal_path(msg["path"])
        if self.keys.changed():
            self.say(self.keys.errors[0] if self.keys.errors else "keys.conf loaded")
        while True:
            try:
                root, files = self.files_q.get_nowait()
            except queue.Empty:
                break
            self.files = (root, time.time(), files)
            if self.finder is not None and root == self.tree.root:
                self.finder["files"] = files
                self.finder["low"] = [f.lower() for f in files]
                self.update_finder()
        while True:
            try:
                root, mode, status = self.status_q.get_nowait()
            except queue.Empty:
                break
            if root == self.tree.root and mode == self.tree.branch_mode:
                if mode and status.base_error and not self.tree.status.base_error:
                    self.say(status.base_error)
                self.tree.status = status
                self.tell_viewer_base()
                self.tree.cache.clear()
                self.rebuild()
                if self.finder is not None and not self.finder["query"]:
                    self.update_finder()  # changed files first, now that we know them
        if time.time() > self.next_listing:  # pick up new and removed files
            self.next_listing = time.time() + STATUS_INTERVAL
            self.tree.cache.clear()
            self.rebuild()
        while True:
            try:
                cwd = self.cwds.get_nowait()
            except queue.Empty:
                break
            if cwd is None:
                self.following = False
                self.say("followed terminal closed")
            elif self.following and os.path.isdir(cwd):
                self.reroot(cwd, reveal=os.path.realpath(cwd))

    def handle(self, key: int) -> "bool | None":
        if key == curses.KEY_RESIZE:
            self.width.resized()
            return None
        if self.finder is not None:
            return self.handle_finder(key)
        row = self.current()
        n = len(self.rows)
        if key == curses.KEY_MOUSE:
            self.mouse()
            return None
        name = key_name(key)
        act = self.keys.get(name)
        if act is None and name == "ctrl+p":
            act = "find"  # what Cmd+Shift+O sends; keep it working unless rebound
        if act == "find":
            self.open_finder()
        elif act == "quit":
            return False
        elif act == "down":
            self.sel = min(n - 1, self.sel + 1)
        elif act == "up":
            self.sel = max(0, self.sel - 1)
        elif act == "page_down":
            self.sel = min(n - 1, self.sel + self.tree_height() // 2)
        elif act == "page_up":
            self.sel = max(0, self.sel - self.tree_height() // 2)
        elif act == "top":
            self.sel = 0
        elif act == "bottom":
            self.sel = n - 1
        elif act == "expand" and row:
            # Like IntelliJ: expand a closed folder, otherwise move down. Holding
            # the key walks down the tree, opening every folder on the way.
            if row.is_dir and not self.tree.is_open(row.rel):
                self.toggle(row, True)
            else:
                self.sel = min(n - 1, self.sel + 1)
        elif act == "collapse" and row:
            # The mirror: collapse an open folder, otherwise move up. Holding it
            # walks up the tree, closing every folder on the way.
            if row.is_dir and self.tree.is_open(row.rel):
                self.toggle(row, False)
            else:
                self.sel = max(0, self.sel - 1)
        elif act == "open" and row:
            self.activate(row)
        elif act == "peek" and row and not row.is_dir:
            self.open_file(row, focus=False)
        elif act == "edit" and row:
            self.edit_file(row)
        elif act == "diff" and row:
            self.show_diff(row)
        elif act == "preview":
            self.preview = not self.preview
        elif act == "preview_diff":
            self.preview_diff = not self.preview_diff
            self.preview_cache = (None, None, [])
        elif act == "preview_down":
            self.preview_scroll += 5
        elif act == "preview_up":
            self.preview_scroll = max(0, self.preview_scroll - 5)
        elif act == "changes":
            self.tree.changes_only = not self.tree.changes_only
            self.rebuild()
            self.say("changes only" if self.tree.changes_only else "all files")
        elif act == "branch":
            self.toggle_branch()
        elif act == "line_counts":
            self.line_counts = not self.line_counts
            save_settings(line_counts=self.line_counts)
            self.say("line counts shown" if self.line_counts else "line counts hidden")
        elif act == "ignored":
            self.tree.show_ignored = not self.tree.show_ignored
            save_settings(show_ignored=self.tree.show_ignored)  # next trees start the same way
            self.rebuild()
            self.say("ignored shown" if self.tree.show_ignored else "ignored hidden")
        elif act == "follow":
            if not self.follow:
                self.say("not started with --follow")
            else:
                self.following = not self.following
                self.say("following terminal" if self.following else "not following")
        elif act == "root_up":
            self.following = False
            old = self.tree.root
            self.tree.set_root(os.path.dirname(old))
            self.tree.reveal(self.tree.rel(old))
            self.refresh_status()
            self.rebuild(keep=self.tree.rel(old))
        elif act == "root_here" and row and row.is_dir:
            self.following = False
            self.tree.set_root(row.path)
            self.sel = 0
            self.refresh_status()
            self.rebuild()
        elif act == "refresh":
            self.tree.cache.clear()
            self.refresh_status()
            self.say("refreshing")
        elif act == "help":
            self.help = True
        cur = self.current()
        if (cur.rel if cur else None) != (row.rel if row else None):
            self.preview_scroll = 0

    # -- go to file ------------------------------------------------------------

    def open_finder(self):
        root = self.tree.root
        self.finder = {"query": "", "sel": 0, "top": 0, "results": [], "files": None, "low": None}
        cached_root, when, files = self.files
        if cached_root == root:
            self.finder["files"], self.finder["low"] = files, [f.lower() for f in files]
            self.update_finder()
        if cached_root != root or time.time() - when > 5:  # (re)index in the background
            threading.Thread(target=lambda: self.files_q.put((root, list_files(root))), daemon=True).start()

    def update_finder(self):
        f = self.finder
        files, low = f["files"], f["low"]
        if files is None:
            return
        query, _ = parse_query(f["query"])
        if not query:  # nothing typed yet: changed files first, like IntelliJ's recent files
            st = self.tree.status

            def unchanged(p: str) -> bool:
                kind = st.of(p, False)[0]
                return kind is None or kind == IGNORED
            f["results"] = [(0, p, []) for p in sorted(files, key=lambda p: (unchanged(p), p))[:FIND_SHOWN]]
        else:
            need = set(query)
            scored = []
            for path, lp in zip(files, low):
                if need.issubset(lp):
                    m = fuzzy(query, path, lp)
                    if m:
                        scored.append((m[0], path, m[1]))
            f["results"] = heapq.nlargest(FIND_SHOWN, scored, key=lambda t: t[0])
        f["sel"] = f["top"] = 0

    def choose(self, rel: str, line: "int | None" = None, open_it: bool = True):
        """Show `rel` in the tree, and open it in the viewer."""
        self.finder = None
        self.tree.reveal(os.path.dirname(rel))
        self.rebuild(keep=rel)
        row = self.current()
        if not row or row.rel != rel:  # hidden by "changes only" or "hide ignored"
            self.tree.changes_only, self.tree.show_ignored = False, True
            self.rebuild(keep=rel)
            row = self.current()
        if not row or row.rel != rel:
            row = Row(os.path.join(self.tree.root, rel), rel, rel.count("/"), False)
        if open_it:
            self.send_to_viewer(row, focus=True, line=line)

    def handle_finder(self, key: int) -> "bool | None":
        f = self.finder
        res = f["results"]
        page = max(1, self.tree_height() - 3)
        if key == 27:
            self.finder = None
        elif key in (10, 13, curses.KEY_ENTER, 9):
            if res:
                _, line = parse_query(f["query"])
                self.choose(res[f["sel"]][1], line, open_it=key != 9)
        elif key in (curses.KEY_UP, 16):
            f["sel"] = max(0, f["sel"] - 1)
        elif key in (curses.KEY_DOWN, 14):
            f["sel"] = min(len(res) - 1, f["sel"] + 1)
        elif key == curses.KEY_PPAGE:
            f["sel"] = max(0, f["sel"] - page)
        elif key == curses.KEY_NPAGE:
            f["sel"] = max(0, min(len(res) - 1, f["sel"] + page))
        elif key in (127, 8, curses.KEY_BACKSPACE):
            f["query"] = f["query"][:-1]
            self.update_finder()
        elif key == 21:  # Ctrl+U
            f["query"] = ""
            self.update_finder()
        elif key == 23:  # Ctrl+W
            f["query"] = re.sub(r"[^/._\- ]*[/._\- ]?$", "", f["query"])
            self.update_finder()
        elif key == curses.KEY_MOUSE:
            self.finder_mouse()
        elif 32 <= key < 127:
            f["query"] += chr(key)
            self.update_finder()
        return None

    def finder_mouse(self):
        try:
            _, x, y, _, bstate = curses.getmouse()
        except curses.error:
            return
        f = self.finder
        if bstate & curses.BUTTON4_PRESSED:
            f["sel"] = max(0, f["sel"] - 3)
        elif bstate & getattr(curses, "BUTTON5_PRESSED", 0x200000):
            f["sel"] = min(len(f["results"]) - 1, f["sel"] + 3)
        elif bstate & (curses.BUTTON1_PRESSED | curses.BUTTON1_CLICKED):
            i = f["top"] + y - 2
            if y >= 2 and 0 <= i < len(f["results"]):
                _, line = parse_query(f["query"])
                self.choose(f["results"][i][1], line)

    def mouse(self):
        try:
            _, x, y, _, bstate = curses.getmouse()
        except curses.error:
            return
        if bstate & curses.BUTTON4_PRESSED:
            if self.preview and x >= self.tree_width():
                self.preview_scroll = max(0, self.preview_scroll - 3)
            else:
                self.sel = max(0, self.sel - 3)
            return
        if bstate & getattr(curses, "BUTTON5_PRESSED", 0x200000):
            if self.preview and x >= self.tree_width():
                self.preview_scroll += 3
            else:
                self.sel = min(len(self.rows) - 1, self.sel + 3)
            return
        if not bstate & (curses.BUTTON1_PRESSED | curses.BUTTON1_CLICKED):
            return
        i = self.top + y - 1
        if y < 1 or i >= len(self.rows) or x >= self.tree_width():
            return
        last, at = self.last_click
        now = time.time()
        if i == self.sel and last == i and now - at < 0.6:
            self.activate(self.rows[i])
            self.last_click = (None, 0)
        elif self.rows[i].is_dir and x < (self.rows[i].depth + 1) * 2:
            self.sel = i
            self.toggle(self.rows[i])  # click on the arrow
        else:
            self.sel = i
            self.last_click = (i, now)

    # -- drawing -----------------------------------------------------------

    def tree_width(self) -> int:
        w = self.scr.getmaxyx()[1]
        return max(20, w * 2 // 5) if self.preview else w

    def tree_height(self) -> int:
        return max(1, self.scr.getmaxyx()[0] - 2)

    def draw(self):
        self.scr.erase()
        self.overlay = []
        h, w = self.scr.getmaxyx()
        if self.finder is not None:
            self.draw_finder(w)
            self.scr.refresh()
            self.paint_icons()
            return
        tw = self.tree_width()
        self.draw_header(tw)
        self.draw_tree(tw)
        if self.preview and w - tw > 10:
            self.draw_preview(tw, w - tw)
        self.draw_footer(w)
        if self.help:
            self.overlay = []  # the help box covers the tree
            self.draw_help()
        self.scr.refresh()
        self.paint_icons()

    def draw_finder(self, width: int):
        f = self.finder
        h = self.scr.getmaxyx()[0]
        dim = self.attr.get(DIM, 0)
        self.put(0, 0, " Go to file", curses.A_BOLD, width)
        res = f["results"]
        if f["files"] is None:
            count = "indexing…"
        else:
            count = f"{len(res)}{'+' if len(res) == FIND_SHOWN else ''} of {len(f['files']):,}"
        self.put(0, max(12, width - len(count) - 1), count, dim)
        self.put(1, 0, " ❯ " + f["query"] + "▏", 0, width)
        rows = max(1, h - 3)
        if f["sel"] < f["top"]:
            f["top"] = f["sel"]
        elif f["sel"] >= f["top"] + rows:
            f["top"] = f["sel"] - rows + 1
        st = self.tree.status
        for y, (_, path, pos) in enumerate(res[f["top"]:f["top"] + rows], start=2):
            i = f["top"] + y - 2
            sel = i == f["sel"]
            rev = curses.A_REVERSE if sel else 0
            if sel:
                self.put(y, 0, " " * width, rev, width)
            kind = st.of(path, False)[0]
            color = self.attr.get(kind, 0) if kind is not None else 0
            cut = path.rfind("/") + 1
            hits = set(pos)
            x = 1
            glyph, gattr = self.icon(path[cut:])
            if glyph:
                self.put(y, x, glyph, (color | rev) if sel else (gattr or color), 2)
                if not sel:
                    self.exact_icon(y, x, glyph, width)
                x += 2
            # file name, then its directory, dimmed; matched letters bold and underlined
            for start, text, base in ((cut, path[cut:], color), (0, path[:cut].rstrip("/"), dim)):
                for k, ch in enumerate(text):
                    if x >= width - 1:
                        break
                    a = base | rev
                    if start + k in hits:
                        a |= curses.A_BOLD | curses.A_UNDERLINE
                    self.put(y, x, ch, a, 1)
                    x += 1
                x += 2
        if f["files"] is not None and not res:
            self.put(2, 3, "no matching files", dim, width - 3)
        self.put(h - 1, 1, "↵ open  tab show in tree  esc cancel", dim, width - 2)

    def draw_header(self, width: int):
        st = self.tree.status
        name = os.path.basename(self.tree.root) or self.tree.root
        self.put(0, 0, " " + name, curses.A_BOLD, width)
        x = len(name) + 2
        if st.is_repo:
            self.put(0, x, " " + st.branch, self.attr.get(HEAD, 0), width - x)
            x += len(st.branch) + 2
            c = st.counts()
            for kind, sym in ((ADDED, "+"), (MODIFIED, "~"), (UNVERSIONED, "?"), (DELETED, "-"), (CONFLICT, "!")):
                n = c.get(kind, 0) + (c.get(RENAMED, 0) if kind == MODIFIED else 0)
                if n:
                    t = f" {sym}{n}"
                    self.put(0, x, t, self.attr.get(kind, 0), width - x)
                    x += len(t)
        if self.tree.branch_mode and st.base:
            t = " vs " + st.base.split("/", 1)[-1] if st.base.startswith("origin/") else " vs " + st.base
            self.put(0, x, t, self.attr.get(HEAD, 0) | curses.A_BOLD, width - x)
            x += len(t)
        flags = ("◉" if self.following else "") + (" Δ" if self.tree.changes_only else "")
        if flags:
            self.put(0, max(x + 1, width - len(flags) - 1), flags, self.attr.get(DIM, 0))

    def draw_tree(self, width: int):
        hgt = self.tree_height()
        if self.sel < self.top:
            self.top = self.sel
        elif self.sel >= self.top + hgt:
            self.top = self.sel - hgt + 1
        st = self.tree.status
        if not self.rows:
            empty = "(empty)"
            if self.tree.changes_only:
                st = self.tree.status
                empty = f"no changes against {st.base}" if self.tree.branch_mode and st.base else "no changes"
            self.put(1, 1, empty, self.attr.get(DIM, 0), width - 1)
        for y, row in enumerate(self.rows[self.top:self.top + hgt], start=1):
            kind, code = st.of(row.rel, row.is_dir)
            attr = self.attr.get(kind, 0) if kind is not None else 0
            if self.top + y - 1 == self.sel:
                attr |= curses.A_REVERSE
                # Fill with the row's own colours, so the bar is one colour from
                # edge to edge, not the name's colour on a default-coloured bar.
                self.put(y, 0, " " * width, attr, width)
            indent = "  " * row.depth
            is_open = row.is_dir and self.tree.is_open(row.rel)
            arrow = ("▾ " if is_open else "▸ ") if row.is_dir else "  "
            base = os.path.basename(row.rel)
            name = base + ("/" if row.is_dir and not self.show_icons else "")
            lead = f" {indent}{arrow}"
            self.put(y, 0, lead, attr, width - 3)
            glyph, gattr = self.icon(base, row.is_dir, is_open)
            if glyph:
                # Selected: the icon takes the row's colours. Reversing its own
                # colour would paint a block of it behind the glyph.
                icon_attr = attr if attr & curses.A_REVERSE else (gattr or attr)
                self.put(y, len(lead), glyph, icon_attr, width - 3 - len(lead))
                if not attr & curses.A_REVERSE:
                    self.exact_icon(y, len(lead), glyph, width - 3)
            x = len(lead) + len(glyph)
            # A long name stops a column short of the git code and ends in …,
            # rather than running into it ("Service.jaM").
            room = width - (4 if code else 3) - x
            if len(name) > room > 1:
                name = name[:room - 1] + "…"
            self.put(y, x, name, attr, width - 3 - x)
            stat = self.tree.status.lines.get(row.rel) if self.line_counts and not row.is_dir else None
            if stat and (stat[0] or stat[1]):
                plus = f"+{stat[0]}" if stat[0] else ""
                minus = f"−{stat[1]}" if stat[1] else ""
                text = (plus + " " + minus).strip()
                sx = width - 4 - len(text)
                if sx > x + len(name):  # only beside the name, never over it
                    selected = attr & curses.A_REVERSE
                    self.put(y, sx, plus, attr if selected else self.attr.get(DIFF_ADD, 0), len(plus))
                    if minus:
                        self.put(y, sx + len(text) - len(minus), minus,
                                 attr if selected else self.attr.get(DIFF_DEL, 0), len(minus))
            if code:
                self.put(y, width - 3, code, attr, 3)

    def preview_lines(self, row: "Row") -> list:
        key = (row.path, self.preview_diff)
        if self.preview_cache[:2] == key:
            return self.preview_cache[2]
        lines = []
        if row.is_dir:
            lines = [(name + ("/" if d else ""), 0) for name, d, _ in self.tree.listdir(row.rel)]
        elif self.preview_diff or row.deleted:
            argv = [a for a in diff_argv(self.tree, row) if a != "--color=always"]
            try:
                out = subprocess.run(argv, cwd=self.tree.root, capture_output=True, timeout=5).stdout
            except (OSError, subprocess.TimeoutExpired):
                out = b""
            for ln in out.decode("utf-8", "replace").splitlines():
                a = 0
                if ln.startswith("+") and not ln.startswith("+++"):
                    a = self.attr.get(DIFF_ADD, 0)
                elif ln.startswith("-") and not ln.startswith("---"):
                    a = self.attr.get(DIFF_DEL, 0)
                elif ln.startswith("@@"):
                    a = self.attr.get(DIFF_HUNK, 0)
                lines.append((ln, a))
            if not lines:
                lines = [("(no changes)", self.attr.get(DIM, 0))]
        else:
            try:
                with open(row.path, "rb") as f:
                    data = f.read(256 * 1024)
            except OSError as e:
                data = str(e).encode()
            if b"\0" in data[:8192]:
                lines = [("(binary file)", self.attr.get(DIM, 0))]
            else:
                lines = [(ln.expandtabs(4), 0) for ln in data.decode("utf-8", "replace").splitlines()]
        self.preview_cache = (row.path, self.preview_diff, lines)
        return lines

    def draw_preview(self, x0: int, width: int):
        hgt = self.tree_height()
        dim = self.attr.get(DIM, 0)
        for y in range(0, hgt + 1):
            self.put(y, x0, "│", dim, 1)
        row = self.current()
        if not row:
            return
        title = ("diff " if self.preview_diff and not row.is_dir else "") + row.rel
        self.put(0, x0 + 2, title, curses.A_BOLD, width - 3)
        lines = self.preview_lines(row)
        self.preview_scroll = max(0, min(self.preview_scroll, max(0, len(lines) - hgt)))
        gutter = len(str(len(lines))) if not (self.preview_diff or row.is_dir) else 0
        for y, (text, attr) in enumerate(lines[self.preview_scroll:self.preview_scroll + hgt], start=1):
            x = x0 + 2
            if gutter:
                self.put(y, x, str(self.preview_scroll + y).rjust(gutter), dim)
                x += gutter + 1
            self.put(y, x, text, attr, x0 + width - x)

    def draw_footer(self, width: int):
        h = self.scr.getmaxyx()[0]
        if self.msg and time.time() - self.msg_at < 3:
            self.put(h - 1, 1, self.msg, curses.A_BOLD, width - 2)
            return
        def first(action: str) -> "str | None":
            names = self.keys.keys.get(action) or []
            return {"enter": "↵", "space": "␣"}.get(names[0], names[0]) if names else None

        parts = [f"{k} {label}" for k, label in
                 ((first(a), label) for a, label in (("open", "open"), ("find", "find"), ("branch", "vs main"),
                                                     ("diff", "diff"), ("edit", "edit"), ("help", "help")))
                 if k]
        hint = "  ".join(parts)
        while parts and width < len(hint) + 2:  # drop from the front; help stays
            parts.pop(0)
            hint = "  ".join(parts)
        self.put(h - 1, 1, hint, self.attr.get(DIM, 0), width - 2)

    def draw_help(self):
        h, w = self.scr.getmaxyx()
        rows = self.keys.help()
        kw = max(len(k) for k, _ in rows) + 2
        keyhelp = [k.ljust(kw) + what for k, what in rows]
        lines = keyhelp + [""] + ["colours:"]
        bw = min(w - 2, max(len(s) for s in keyhelp) + 4)
        bh = min(h - 2, len(lines) + len(LEGEND) + 2)
        y0, x0 = max(0, (h - bh) // 2), max(0, (w - bw) // 2)
        for y in range(bh):
            self.put(y0 + y, x0, " " * bw, curses.A_REVERSE if y in (0, bh - 1) else 0, bw)
        self.put(y0, x0 + 2, " frex keys ", curses.A_REVERSE | curses.A_BOLD, bw - 2)
        y = y0 + 1
        for s in lines:
            self.put(y, x0 + 2, s, 0, bw - 3)
            y += 1
        for kind, label in LEGEND:
            if y >= y0 + bh - 1:
                break
            self.put(y, x0 + 4, "■ " + label, self.attr.get(kind, 0), bw - 5)
            y += 1


def main():
    ap = argparse.ArgumentParser(description="IntelliJ-style file tree for Rex")
    ap.add_argument("dir", nargs="?", help="directory to show (default: followed terminal's, or .)")
    ap.add_argument("--follow", metavar="BLOCK", help="track this Rex terminal's working directory")
    ap.add_argument("--find", action="store_true", help="start in Go to File")
    ap.add_argument("--width", type=float, help="share of the tab to open at, until you resize it")
    ap.add_argument("--restore", help=argparse.SUPPRESS)  # state saved by restart()
    args = ap.parse_args()
    state = None
    if args.restore:
        try:
            with open(args.restore) as f:
                state = json.load(f)
            os.unlink(args.restore)
        except (OSError, ValueError):
            state = None

    start = (state or {}).get("root") or args.dir or (initial_cwd(args.follow) if args.follow else None) or os.getcwd()
    start = os.path.realpath(os.path.expanduser(start))
    root = toplevel(start) or start

    def ui(scr: "curses.window"):
        app = App(scr, root, args.follow)
        saved = load_settings().get("tree_width")
        want = saved if isinstance(saved, (int, float)) and 0.05 <= saved <= 0.95 else (args.width or 0.25)
        # After a self-restart the pane is already laid out: only watch.
        app.width = Width(app.viewer.me, want, fixing=not state)
        if state:
            app.restore(state)
        elif start != root:
            app.tree.reveal(app.tree.rel(start))
            app.rebuild(keep=app.tree.rel(start))
        if args.find:
            app.open_finder()
        app.run()

    os.environ.setdefault("ESCDELAY", "25")
    try:
        curses.wrapper(ui)
    except KeyboardInterrupt:
        pass


if __name__ == "__main__":
    main()
