#!/usr/bin/env python3
"""frex viewer: an editor-style, tabbed file viewer pane for the frex tree.

It runs in a pane labelled "Viewer". The tree finds the Viewer pane in its own
Rex tab (starting one if there is none) and sends it files to open over a Unix
socket derived from the pane's block id, one JSON object per connection:

    {"op": "open" | "edit", "path": ..., "kind": ..., "diff": [argv] | null,
     "cwd": ..., "mode": "view" | "diff", "focus": bool,
     "rev": commit | null, "rev_name": "main" | null}   (null: compare with HEAD)

When the tree's comparison point changes (branch mode), it sends
    {"op": "base", "root": ..., "rev": ..., "rev_name": ..., "files": {path: kind} | null}
and open files under root move to it.

It draws with 24-bit colour and the kitty graphics protocol (which Rex's
terminal supports), not curses: an IntelliJ-style dark theme, syntax
highlighting (Pygments, when installed), change markers in the gutter,
diffs with tinted lines, rendered Markdown and inline images.

Text files can be edited in place: a caret, selection, undo, live
highlighting and gutter marks, saved with Cmd+S or Ctrl+S. Keys arrive in
the kitty keyboard protocol, so Esc and Cmd shortcuts are unambiguous.
"""
import argparse
import base64
import codecs
import difflib
import fcntl
import hashlib
import json
import os
import queue
import re
import select
import shlex
import shutil
import signal
import socket
import struct
import subprocess
import sys
import tempfile
import termios
import threading
import time
import tty
import unicodedata
from collections import namedtuple

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import icons  # noqa: E402  (next to this file)
import keys  # noqa: E402
from gitbin import GIT  # noqa: E402

try:
    from pygments import lex
    from pygments.lexers import SwiftLexer, get_lexer_by_name, get_lexer_for_filename
    from pygments.token import Token
    from pygments.util import ClassNotFound
except ImportError:  # still works, without highlighting
    lex = None

# ---------------------------------------------------------------- theme
# IntelliJ "New UI" dark.


def rgb(h: str) -> tuple:
    return int(h[1:3], 16), int(h[3:5], 16), int(h[5:7], 16)


DARK_SYNTAX = [  # IntelliJ Darcula / New UI dark; most specific first
    ("Comment.Preproc", "#B3AE60", False), ("Comment", "#7A7E85", True),
    ("String.Doc", "#5F826B", True), ("String.Escape", "#CF8E6D", False),
    ("String.Interpol", "#CF8E6D", False), ("String", "#6AAB73", False),
    ("Number", "#2AACB8", False), ("Keyword", "#CF8E6D", False),
    ("Name.Builtin.Pseudo", "#94558D", False), ("Name.Builtin", "#8888C6", False),
    ("Name.Function.Magic", "#B200B2", False), ("Name.Function", "#56A8F5", False),
    ("Name.Decorator", "#B3AE60", False), ("Name.Constant", "#C77DBB", False),
    ("Name.Variable.Instance", "#C77DBB", False), ("Name.Variable", "#C77DBB", False),
    ("Name.Class", "#5DB8A6", False), ("Name.Tag", "#D5B778", False),
    ("Name.Attribute", "#BABABA", False), ("Name.Entity", "#6AAB73", False),
    ("Name.Label", "#56A8F5", False), ("Operator.Word", "#CF8E6D", False),
    ("Generic.Inserted", "#6AAB73", False), ("Generic.Deleted", "#C75450", False),
    ("Generic.Emph", None, True),
]
LIGHT_SYNTAX = [  # IntelliJ Light
    ("Comment.Preproc", "#9E880D", False), ("Comment", "#8C8C8C", True),
    ("String.Doc", "#8C8C8C", True), ("String.Escape", "#0037A6", False),
    ("String.Interpol", "#0037A6", False), ("String", "#067D17", False),
    ("Number", "#1750EB", False), ("Keyword", "#0033B3", False),
    ("Name.Builtin.Pseudo", "#94558D", False), ("Name.Builtin", "#000080", False),
    ("Name.Function.Magic", "#B200B2", False), ("Name.Function", "#00627A", False),
    ("Name.Decorator", "#9E880D", False), ("Name.Constant", "#871094", False),
    ("Name.Variable.Instance", "#871094", False), ("Name.Variable", "#871094", False),
    ("Name.Class", "#00756E", False), ("Name.Tag", "#0033B3", False),
    ("Name.Attribute", "#174AD4", False), ("Name.Entity", "#067D17", False),
    ("Name.Label", "#00627A", False), ("Operator.Word", "#0033B3", False),
    ("Generic.Inserted", "#067D17", False), ("Generic.Deleted", "#C00000", False),
    ("Generic.Emph", None, True),
]
# Colours that keep their hue in either theme; the rest are blended from the
# terminal's own background and text colours, so the viewer matches Rex.
FIXED = {
    False: {"accent": "#3574F0", "link": "#548AF7", "hunk": "#7EA4E8", "mark_add": "#549159",
            "mark_mod": "#3D6FD6", "mark_del": "#C75450", "check": "#5FB865",
            "added": "#62B543", "modified": "#6897BB", "unversioned": "#D1675A",
            "ignored": "#848504", "conflict": "#E06C75", "deleted": "#7A7E85"},
    True: {"accent": "#3574F0", "link": "#2A5DD4", "hunk": "#2D5BBF", "mark_add": "#5FAD65",
           "mark_mod": "#4A7FE0", "mark_del": "#D45D59", "check": "#3E8F47",
           "added": "#067D17", "modified": "#0032A0", "unversioned": "#993300",
           "ignored": "#7D7D00", "conflict": "#C00000", "deleted": "#6C6C6C"},
}
DEFAULT_BG = {False: "#1E1F22", True: "#FFFFFF"}
DEFAULT_FG = {False: "#BCBEC4", True: "#080808"}

C = {}
SYNTAX = DARK_SYNTAX


def mix(a: tuple, b: tuple, t: float) -> tuple:
    return tuple(max(0, min(255, round(x + (y - x) * t))) for x, y in zip(a, b))


def luminance(c: tuple) -> float:
    return (0.2126 * c[0] + 0.7152 * c[1] + 0.0722 * c[2]) / 255


def set_theme(bg: "tuple | None" = None, fg: "tuple | None" = None, light: "bool | None" = None) -> bool:
    """Build the palette from the terminal's colours. Returns True if light."""
    global SYNTAX, DIM
    if light is None:
        light = luminance(bg) > 0.5 if bg else False
    bg = bg or rgb(DEFAULT_BG[light])
    fg = fg or rgb(DEFAULT_FG[light])
    C.clear()
    C.update({k: rgb(v) for k, v in FIXED[light].items()})
    C.update(bg=bg, fg=fg,
             bar=mix(bg, fg, 0.05), code_bg=mix(bg, fg, 0.05), thumb=mix(bg, fg, 0.22),
             border=mix(bg, fg, 0.18), gutter=mix(bg, fg, 0.35), dim=mix(bg, fg, 0.5),
             quote=mix(bg, fg, 0.6), bar_fg=mix(bg, fg, 0.65), heading=mix(bg, fg, 1.12),
             add_bg=mix(bg, rgb("#5FB865"), 0.16), del_bg=mix(bg, rgb("#E06C75"), 0.16),
             hunk_bg=mix(bg, C["accent"], 0.10), find=mix(bg, rgb("#E2B93D"), 0.40 if light else 0.30),
             sel=mix(bg, C["accent"], 0.30 if light else 0.38), caret_row=mix(bg, C["accent"], 0.16 if light else 0.24))
    SYNTAX = LIGHT_SYNTAX if light else DARK_SYNTAX
    DIM = St(fg=C["dim"])
    _sgr_cache.clear()
    _tok_cache.clear()
    return light


def parse_color(value: str) -> "tuple | None":
    """'rgb:ffff/ffff/ffff' (1-4 hex digits per channel) -> (r, g, b)."""
    m = re.match(r"rgba?:([0-9a-fA-F]{1,4})/([0-9a-fA-F]{1,4})/([0-9a-fA-F]{1,4})", value)
    if not m:
        return None
    return tuple(round(int(h, 16) / (16 ** len(h) - 1) * 255) for h in m.groups())


St = namedtuple("St", "fg bg bold italic ul strike link", defaults=(None, None, False, False, None, False, None))
PLAIN = St()
DIM = St()
_sgr_cache = {}
_tok_cache = {}
set_theme()
KEYLOG = os.environ.get("FREX_KEYLOG")  # debug: log raw terminal input here


def debug(text: str):
    if KEYLOG:
        with open(KEYLOG, "a") as f:
            f.write(f"{time.time():.3f} {text}\n")
TEXT_LIMIT = 2 * 1024 * 1024   # bytes read from a file
HIGHLIGHT_LIMIT = 400 * 1024   # larger files are shown without highlighting
IMAGE_EXT = {".png", ".jpg", ".jpeg", ".gif", ".bmp", ".tif", ".tiff", ".webp", ".heic",
             ".ico", ".icns", ".pdf", ".svg"}
MARKDOWN_EXT = {".md", ".markdown", ".mdown", ".mkd", ".mdx"}
# Control characters in a file must never reach the terminal.
SAFE = {i: 0x2400 + i for i in range(32) if i not in (9, 10)}
SAFE[127] = 0x2421

def sgr(st: "St", bg: tuple) -> str:
    key = (st, bg)
    s = _sgr_cache.get(key)
    if s is None:
        fg = st.fg or C["fg"]
        b = st.bg or bg
        codes = ["0", "38;2;%d;%d;%d" % fg, "48;2;%d;%d;%d" % b]
        if st.bold:
            codes.append("1")
        if st.italic:
            codes.append("3")
        if st.strike:
            codes.append("9")
        if st.ul:
            codes += ["4", "58;2;%d;%d;%d" % st.ul]
        s = _sgr_cache[key] = "\x1b[" + ";".join(codes) + "m"
    return s


def _token(name: str) -> object:
    """Resolve "String.Doc" through Pygments' aliases (String is Literal.String)."""
    head, *rest = name.split(".")
    t = getattr(Token, head)
    if head in ("String", "Number"):
        t = getattr(Token.Literal, head)
    for part in rest:
        t = getattr(t, part)
    return t


def token_style(ttype: object) -> "St":
    st = _tok_cache.get(ttype)
    if st is None:
        st = PLAIN
        for name, color, italic in SYNTAX:
            if ttype in _token(name):
                st = St(fg=rgb(color) if color else None, italic=italic)
                break
        _tok_cache[ttype] = st
    return st


# ---------------------------------------------------------------- text width


def cw(ch: str) -> int:
    if unicodedata.combining(ch):
        return 0
    return 2 if unicodedata.east_asian_width(ch) in "WF" else 1


def strw(s: str) -> int:
    return len(s) if s.isascii() else sum(cw(c) for c in s)


def segw(segs: "list | tuple") -> int:
    return sum(strw(t) for t, _ in segs)


def clip(segs: list, skip: int, width: int) -> tuple:
    """Cut `width` columns out of segs, after skipping `skip` columns."""
    out, col, used = [], 0, 0
    for text, st in segs:
        if used >= width:
            break
        if text.isascii():
            n = len(text)
            if col + n <= skip:
                col += n
                continue
            a = max(0, skip - col)
            piece = text[a:a + width - used]
            col += n
            if piece:
                out.append((piece, st))
                used += len(piece)
            continue
        buf = []
        for ch in text:
            w = cw(ch)
            if col < skip:
                col += w
                if col > skip:  # a wide character cut in half
                    buf.append(" ")
                    used += 1
                continue
            if used + w > width:
                break
            buf.append(ch)
            used += w
            col += w
        if buf:
            out.append(("".join(buf), st))
    return out, used


def overlay(segs: list, ranges: list, bg: tuple) -> list:
    """Give the columns in `ranges` (char offsets) a background."""
    if not ranges:
        return segs
    out, pos = [], 0
    for text, st in segs:
        start, end = pos, pos + len(text)
        cuts = {0, len(text)}
        for a, b in ranges:
            if a < end and b > start:
                cuts.add(max(a, start) - start)
                cuts.add(min(b, end) - start)
        cuts = sorted(cuts)
        for i in range(len(cuts) - 1):
            piece = text[cuts[i]:cuts[i + 1]]
            p = start + cuts[i]
            hit = any(a <= p < b for a, b in ranges)
            out.append((piece, st._replace(bg=bg) if hit else st))
        pos = end
    return out


def wrap_words(segs: list, width: int, first: tuple = (), rest: tuple = ()) -> list:
    """Word-wrap segments to `width`, with prefixes for the first and later lines."""
    width = max(4, width)
    lines, cur = [], list(first)
    curw = start = segw(cur)
    indent = segw(rest)
    for text, st in segs:
        for piece in re.findall(r"\S+|\s+", text):
            if piece.isspace():
                if curw > start and curw < width:
                    cur.append((" ", st))
                    curw += 1
                continue
            w = strw(piece)
            if curw + w > width and curw > start:
                while cur and cur[-1][0] == " ":
                    cur.pop()
                lines.append(cur)
                cur, curw = list(rest), indent
                start = indent
            while w > width - curw:  # a word longer than the line
                part, used = clip([(piece, st)], 0, max(1, width - curw))
                cur += part
                lines.append(cur)
                piece = piece[len(part[0][0]):] if part else piece[1:]
                w = strw(piece)
                cur, curw = list(rest), indent
                start = indent
            if piece:
                cur.append((piece, st))
                curw += w
    lines.append(cur)
    return lines


def wrap_chars(segs: list, width: int) -> list:
    if width <= 0:
        return [segs]
    total = segw(segs)
    if total <= width:
        return [segs]
    return [clip(segs, s, width)[0] for s in range(0, total, width)]


# ---------------------------------------------------------------- highlighting


# Files Pygments doesn't know by name, and the lexer that reads them well.
# Bazel's Starlark is Python syntax; Pygments maps BUILD and *.bzl but not these.
EXTRA_LEXERS = {
    ".bazel": "python", ".star": "python", ".sky": "python",
    "Tiltfile": "python", ".bazelrc": "bash", ".bazelversion": "text",
}


if lex is not None:
    class FrexSwiftLexer(SwiftLexer):
        """Pygments' Swift lexer, with the types and attributes it leaves plain.

        It reads @MainActor as punctuation and a name, and any type it has no
        list entry for (URL, Data, your own) as a bare name. Here an attribute
        is a decorator, and a capitalised name is a type, as Swift names them.
        """

        def get_tokens_unprocessed(self, text: str) -> object:
            at = None  # a held "@", until the next token says what it belongs to
            for index, ttype, value in super().get_tokens_unprocessed(text):
                if at is not None:
                    attr = ttype in Token.Name or ttype in Token.Keyword
                    yield at[0], Token.Name.Decorator if attr else at[1], "@"
                    at = None
                    if attr:
                        yield index, Token.Name.Decorator, value
                        continue
                if ttype is Token.Punctuation and value == "@":
                    at = (index, ttype)
                    continue
                if ttype is Token.Name and value[:1].isupper():
                    ttype = Token.Name.Class
                yield index, ttype, value
            if at is not None:
                yield at[0], at[1], "@"


def lexer_for(path: "str | None" = None, lang: "str | None" = None) -> object:
    if lex is None:
        return None
    opts = dict(stripnl=False, stripall=False, ensurenl=False)
    try:
        found = get_lexer_by_name(lang, **opts) if lang else get_lexer_for_filename(path, **opts)
        return FrexSwiftLexer(**opts) if type(found) is SwiftLexer else found
    except ClassNotFound:
        pass
    name = os.path.basename(path or "")
    extra = EXTRA_LEXERS.get(name) or EXTRA_LEXERS.get(os.path.splitext(name)[1].lower())
    if extra:
        try:
            return get_lexer_by_name(extra, **opts)
        except ClassNotFound:
            pass
    return None


def highlight(text: str, lexer: object) -> list:
    """Split text into lines of (text, style) segments."""
    if lexer is None or len(text) > HIGHLIGHT_LIMIT:
        return [[(ln, PLAIN)] if ln else [] for ln in text.split("\n")]
    lines = [[]]
    for ttype, value in lex(text, lexer):
        st = token_style(ttype)
        parts = value.split("\n")
        for i, p in enumerate(parts):
            if i:
                lines.append([])
            if p:
                lines[-1].append((p, st))
    return lines


def clean(text: str) -> str:
    return text.replace("\r\n", "\n").expandtabs(4).translate(SAFE)


# ---------------------------------------------------------------- lines


class Line:
    __slots__ = ("segs", "bg", "mark", "num")

    def __init__(self, segs: list, bg: "tuple | None" = None, mark: "str | None" = None, num: "int | None" = None):
        self.segs, self.bg, self.mark, self.num = segs, bg, mark, num


# ---------------------------------------------------------------- markdown

MD_INLINE = re.compile(
    r"(?P<tick>`+)(?P<code>.+?)(?P=tick)"
    r"|\*\*(?P<b1>.+?)\*\*|__(?P<b2>.+?)__"
    r"|~~(?P<s>.+?)~~"
    r"|!\[(?P<alt>[^\]]*)\]\((?P<src>[^)\s]+)[^)]*\)"
    r"|\[(?P<lt>[^\]]+)\]\((?P<lu>[^)\s]+)[^)]*\)"
    r"|<(?P<au>https?://[^>\s]+)>"
    r"|(?<![\w*])\*(?!\s)(?P<i1>.+?)(?<!\s)\*(?!\w)"
    r"|(?<![\w_])_(?!\s)(?P<i2>.+?)(?<!\s)_(?!\w)"
)
MD_TABLE_SEP = re.compile(r"^\s*\|?\s*:?-{2,}:?\s*(\|\s*:?-{2,}:?\s*)*\|?\s*$")
MD_LIST = re.compile(r"^(\s*)([-*+]|\d+[.)])\s+(.*)")
MD_BLOCK = re.compile(r"^\s*(#{1,6}\s|```|~~~|>|([-*+]|\d+[.)])\s|\|)")


def md_link(url: str, base_dir: str) -> "str | None":
    if re.match(r"^[a-z][a-z0-9+.-]*:", url, re.I):
        return url
    path = url.split("#", 1)[0]
    return "file://" + os.path.normpath(os.path.join(base_dir, path)) if path else None


def md_inline(text: str, base: "St", base_dir: str) -> list:
    segs, pos = [], 0
    for m in MD_INLINE.finditer(text):
        if m.start() > pos:
            segs.append((text[pos:m.start()], base))
        g = m.groupdict()
        if g["code"] is not None:
            segs.append((g["code"], base._replace(bg=C["code_bg"], bold=False, italic=False)))
        elif g["b1"] or g["b2"]:
            segs += md_inline(g["b1"] or g["b2"], base._replace(bold=True), base_dir)
        elif g["s"]:
            segs += md_inline(g["s"], base._replace(strike=True, fg=C["dim"]), base_dir)
        elif g["src"] is not None:
            segs.append(("▣ " + (g["alt"] or g["src"]),
                         base._replace(fg=C["link"], link=md_link(g["src"], base_dir))))
        elif g["lt"]:
            segs += md_inline(g["lt"], base._replace(fg=C["link"], ul=C["link"],
                                                     link=md_link(g["lu"], base_dir)), base_dir)
        elif g["au"]:
            segs.append((g["au"], base._replace(fg=C["link"], ul=C["link"], link=g["au"])))
        else:
            segs += md_inline(g["i1"] or g["i2"], base._replace(italic=True), base_dir)
        pos = m.end()
    if pos < len(text):
        segs.append((text[pos:], base))
    return segs


def md_cells(row: str) -> list:
    row = row.strip()
    if row.startswith("|"):
        row = row[1:]
    if row.endswith("|") and not row.endswith("\\|"):
        row = row[:-1]
    return [c.strip().replace("\\|", "|") for c in re.split(r"(?<!\\)\|", row)]


def md_table(rows: list, width: int, base_dir: str) -> list:
    head, aligns_row, body = md_cells(rows[0]), md_cells(rows[1]), [md_cells(r) for r in rows[2:]]
    n = max(len(head), *(len(r) for r in body)) if body else len(head)
    aligns = []
    for i in range(n):
        a = aligns_row[i] if i < len(aligns_row) else ""
        aligns.append("c" if a.startswith(":") and a.endswith(":") else "r" if a.endswith(":") else "l")
    grid = [[md_inline(c, St(bold=(r == 0)), base_dir) for c in row + [""] * (n - len(row))]
            for r, row in enumerate([head] + body)]
    widths = [max(3, max(segw(row[i]) for row in grid)) for i in range(n)]
    while sum(widths) + 3 * n + 1 > width and max(widths) > 3:
        widths[widths.index(max(widths))] -= 1
    b = St(fg=C["border"])

    def rule(left: str, mid: str, right: str) -> "Line":
        return Line([(left + mid.join("─" * (w + 2) for w in widths) + right, b)])

    out = [rule("┌", "┬", "┐")]
    for r, row in enumerate(grid):
        segs = [("│", b)]
        for i, cell in enumerate(row):
            w = widths[i]
            if segw(cell) > w:
                cell = clip(cell, 0, w - 1)[0] + [("…", DIM)]
            pad = w - segw(cell)
            left = pad // 2 if aligns[i] == "c" else pad if aligns[i] == "r" else 0
            segs += [(" " + " " * left, PLAIN)] + cell + [(" " * (pad - left) + " ", PLAIN), ("│", b)]
        out.append(Line(segs))
        if r == 0:
            out.append(rule("├", "┼", "┤"))
    out.append(rule("└", "┴", "┘"))
    return out


def md_render(text: str, width: int, base_dir: str) -> list:
    out, para = [], []
    lines = text.split("\n")

    def blank():
        if out and out[-1].segs:
            out.append(Line([]))

    def flush():
        if para:
            segs = md_inline(" ".join(s.strip() for s in para), PLAIN, base_dir)
            out.extend(Line(l) for l in wrap_words(segs, width))
            para.clear()

    i = 0
    while i < len(lines):
        ln = lines[i]
        fence = re.match(r"^\s*(`{3,}|~{3,})\s*([\w+#.-]*)", ln)
        if fence:
            flush()
            blank()
            mark, lang = fence.group(1), fence.group(2)
            j = i + 1
            while j < len(lines) and not lines[j].strip().startswith(mark):
                j += 1
            code = "\n".join(lines[i + 1:j])
            label = [(" " * max(0, width - len(lang) - 1) + lang, DIM)] if lang else []
            out.append(Line(label, bg=C["code_bg"]))
            for segs in highlight(code, lexer_for(lang=lang) if lang else None):
                out.append(Line([(" ", PLAIN)] + segs, bg=C["code_bg"]))
            out.append(Line([], bg=C["code_bg"]))
            out.append(Line([]))
            i = j + 1
            continue
        if not ln.strip():
            flush()
            blank()
            i += 1
            continue
        h = re.match(r"^(#{1,6})\s+(.*?)\s*#*\s*$", ln)
        if h:
            flush()
            blank()
            level = len(h.group(1))
            fg = C["heading"] if level <= 4 else C["fg"]
            for l in wrap_words(md_inline(h.group(2), St(fg=fg, bold=True), base_dir), width):
                out.append(Line(l))
            if level <= 2:
                out.append(Line([(("━" if level == 1 else "─") * width, St(fg=C["border"]))]))
            out.append(Line([]))
            i += 1
            continue
        if re.match(r"^\s*([-*_])(\s*\1){2,}\s*$", ln):
            flush()
            out.append(Line([("─" * width, St(fg=C["border"]))]))
            i += 1
            continue
        if "|" in ln and i + 1 < len(lines) and MD_TABLE_SEP.match(lines[i + 1]):
            flush()
            j = i + 2
            while j < len(lines) and "|" in lines[j] and lines[j].strip():
                j += 1
            out.extend(md_table(lines[i:j], width, base_dir))
            i = j
            continue
        if re.match(r"^\s*>", ln):
            flush()
            quote = []
            while i < len(lines) and re.match(r"^\s*>", lines[i]):
                quote.append(re.sub(r"^\s*>\s?", "", lines[i]))
                i += 1
            bar = [("▎ ", St(fg=C["accent"]))]
            segs = md_inline(" ".join(q.strip() for q in quote), St(fg=C["quote"], italic=True), base_dir)
            out.extend(Line(l) for l in wrap_words(segs, width, bar, bar))
            continue
        li = MD_LIST.match(ln)
        if li:
            flush()
            indent, marker, body = li.groups()
            level = len(indent.replace("\t", "    ")) // 2
            j = i + 1
            while (j < len(lines) and lines[j].strip() and lines[j].startswith(" ")
                   and not MD_LIST.match(lines[j]) and not MD_BLOCK.match(lines[j])):
                body += " " + lines[j].strip()
                j += 1
            pad = "  " * level
            task = re.match(r"^\[([ xX])\]\s+(.*)", body)
            if task:
                done = task.group(1) != " "
                bullet = [(pad + ("☑ " if done else "☐ "), St(fg=C["check"] if done else C["dim"]))]
                body = task.group(2)
            elif marker[0].isdigit():
                bullet = [(pad + marker + " ", St(fg=C["dim"]))]
            else:
                bullet = [(pad + "•◦▪"[level % 3] + " ", St(fg=C["accent"]))]
            hang = [(" " * segw(bullet), PLAIN)]
            base = St(fg=C["dim"], strike=True) if task and task.group(1) != " " else PLAIN
            out.extend(Line(l) for l in wrap_words(md_inline(body, base, base_dir), width, bullet, hang))
            i = j
            continue
        para.append(ln)
        i += 1
    flush()
    while out and not out[-1].segs and out[-1].bg is None:
        out.pop()
    return out


# ---------------------------------------------------------------- images


def png_size(path: str) -> "tuple | None":
    try:
        with open(path, "rb") as f:
            head = f.read(24)
    except OSError:
        return None
    if head[:8] != b"\x89PNG\r\n\x1a\n":
        return None
    return struct.unpack(">II", head[16:24])


def to_png(path: str) -> "str | None":
    """A PNG of the file, converted with sips or Quick Look (macOS) or ImageMagick if needed."""
    try:
        st = os.stat(path)
    except OSError:
        return None
    ext = os.path.splitext(path)[1].lower()
    if ext == ".png" and st.st_size < 4 * 1024 * 1024:
        return path
    key = hashlib.sha1(f"{path}:{st.st_mtime_ns}".encode()).hexdigest()[:16]
    out = os.path.join(tempfile.gettempdir(), f"frex-img-{key}.png")
    if os.path.exists(out):
        return out
    if shutil.which("sips"):
        r = subprocess.run(["sips", "-s", "format", "png", "-Z", "2400", path, "--out", out],
                           capture_output=True, timeout=20)
        if r.returncode == 0 and png_size(out):
            return out
    if shutil.which("qlmanage"):
        d = tempfile.mkdtemp(prefix="frex-ql-")
        subprocess.run(["qlmanage", "-t", "-s", "1600", "-o", d, path], capture_output=True, timeout=20)
        made = os.path.join(d, os.path.basename(path) + ".png")
        if os.path.exists(made):
            shutil.move(made, out)
            shutil.rmtree(d, ignore_errors=True)
            return out
        shutil.rmtree(d, ignore_errors=True)
    magick = shutil.which("magick") or shutil.which("convert")  # Linux: ImageMagick
    if magick:
        r = subprocess.run([magick, path + "[0]", "-resize", "2400x2400>", out], capture_output=True, timeout=20)
        if r.returncode == 0 and png_size(out):
            return out
    return None


def human(n: float) -> str:
    for unit in ("B", "KB", "MB", "GB"):
        if n < 1024 or unit == "GB":
            return f"{n:.0f} {unit}" if unit == "B" else f"{n:.1f} {unit}"
        n /= 1024


# ---------------------------------------------------------------- documents

_image_ids = iter(range(1, 1 << 30))


class Doc:
    def __init__(self, msg: dict):
        self.path = msg["path"]
        self.top = 0
        self.left = 0
        self.wrap = False
        self.raw = False
        self.gfx = None   # (id, png, w, h) once prepared
        self.gfx_sent = False
        self.ed = None        # a Buffer while the file is being edited or has unsaved changes
        self.editing = False  # keys go to the editor
        self.cursor = 0       # the highlighted line while viewing: a display row
        self.md_preview = False  # Markdown preview was on before editing started
        self.update(msg)

    def update(self, msg: dict):
        self.msg = msg
        self.kind = msg.get("kind")
        self.diff = msg.get("diff")
        self.cwd = msg.get("cwd") or os.path.dirname(self.path)
        self.rev = msg.get("rev") or "HEAD"           # what changes are measured against
        self.rev_name = msg.get("rev_name") or "HEAD"
        self.show_diff = msg.get("mode") == "diff" and bool(self.diff)
        if self.show_diff:
            self.editing = False
        self.reload()

    # -- editing -------------------------------------------------------------

    def open_buffer(self) -> "str | None":
        """Load the file into an edit buffer. Returns an error message, or None."""
        stamp = self.stamp_now()
        try:
            with open(self.path, "rb") as f:
                data = f.read(TEXT_LIMIT + 1)
        except OSError as e:
            return e.strerror or str(e)
        if len(data) > TEXT_LIMIT:
            return f"Too large to edit here (over {human(TEXT_LIMIT)}); press E for $EDITOR"
        if b"\0" in data[:8192]:
            return "Binary file; press o to open it in its app"
        try:
            text = data.decode("utf-8")
        except UnicodeDecodeError:
            return "Not UTF-8 text; press E to edit it in $EDITOR"
        old = self.ed
        self.ed = Buffer(text, self.lexer)
        self.stamp = stamp
        if old:
            self.ed.base = old.base
            self.ed.move_to(old.row, old.col)
        else:
            self.ed.base = self.head_lines()
        return None

    def head_lines(self) -> "list | None":
        """The file's lines at the compared revision, or None if git doesn't have it."""
        try:
            r = subprocess.run([GIT, "show", self.rev + ":./" + self.name], cwd=os.path.dirname(self.path),
                               capture_output=True, timeout=5)
        except (OSError, subprocess.TimeoutExpired):
            return None
        if r.returncode:
            return None
        text = r.stdout.decode("utf-8", "replace").replace("\r\n", "\n")
        return (text[:-1] if text.endswith("\n") else text).split("\n")

    def edit_marks(self) -> dict:
        """Gutter marks for the buffer against the compared revision, computed in memory as you type."""
        ed = self.ed
        if ed.base is None:
            if self.kind in ("unversioned", "added"):
                return {i: "add" for i in range(1, len(ed.lines) + 1)}
            return {}
        if len(ed.lines) > 20000:
            return {}
        marks = {}
        sm = difflib.SequenceMatcher(None, ed.base, ed.lines, autojunk=False)
        for tag, i1, i2, j1, j2 in sm.get_opcodes():
            if tag == "delete":
                marks.setdefault(max(1, j1), "del")
            elif tag != "equal":
                for j in range(j1, j2):
                    marks[j + 1] = "add" if tag == "insert" else "mod"
        return marks

    def refresh_buffer(self):
        """Re-highlight and re-mark the buffer once typing pauses."""
        ed = self.ed
        ed.tokens = highlight(ed.text(), self.lexer)
        ed.marks = self.edit_marks()
        ed.stale = 0

    def source_row(self, width: int, at: "int | None" = None) -> int:
        """The file line at display row `at` (default: the top of the view)."""
        if self.type == "markdown" and not self.raw and not self.show_diff:
            return 0
        lines = self.lines(width)
        for ln in reversed(lines[:(self.top if at is None else at) + 1]):
            if ln.num:
                return ln.num - 1
        return 0

    @property
    def name(self) -> str:
        return os.path.basename(self.path)

    @property
    def ext(self) -> str:
        return os.path.splitext(self.path)[1].lower()

    def stamp_now(self) -> "tuple | None":
        try:
            st = os.stat(self.path)
            return st.st_mtime_ns, st.st_size
        except OSError:
            return None

    def reload(self):
        self.stamp = self.stamp_now()
        self.checked = time.time()
        self.cache = {}
        self._diff = None
        self.error = None
        self.text = None
        self.binary = False
        self.size = self.stamp[1] if self.stamp else 0
        self.lexer = None
        self.type = "text"
        if self.ext in IMAGE_EXT and not self.show_diff:
            self.type = "image"
            self.gfx, self.gfx_sent = None, False
            return
        if self.ext in MARKDOWN_EXT:
            self.type = "markdown"
        try:
            with open(self.path, "rb") as f:
                data = f.read(TEXT_LIMIT)
        except OSError as e:
            if not self.show_diff:
                self.error = str(e)
            data = b""
        if b"\0" in data[:8192]:
            self.binary = True
            self.type = "binary"
            return
        self.truncated = len(data) == TEXT_LIMIT
        self.text = clean(data.decode("utf-8", "replace"))
        if self.text.endswith("\n"):
            self.text = self.text[:-1]
        self.lexer = lexer_for(path=self.path)
        self.tokens = None
        self.marks = None

    def changed_on_disk(self) -> bool:
        if time.time() - self.checked < 1:
            return False
        self.checked = time.time()
        if self.stamp_now() != self.stamp:
            if self.ed is not None:
                if not self.ed.dirty:  # nothing to lose: take the new text
                    self.open_buffer()
                    return True
                if not self.ed.conflict:  # keep your changes; saving will ask
                    self.ed.conflict = True
                    return True
                return False
            top = self.top
            self.reload()
            self.top = top
            return True
        return False

    # -- content -----------------------------------------------------------

    def gutter_marks(self, count: int) -> dict:
        """Lines changed since the compared revision, like IntelliJ's gutter: {line: add|mod|del}."""
        r = None
        try:
            r = subprocess.run([GIT, "diff", "-U0", "--no-color", "--no-ext-diff", self.rev, "--", self.path],
                               cwd=self.cwd, capture_output=True, timeout=5)
        except (OSError, subprocess.TimeoutExpired):
            pass
        out = r.stdout.decode("utf-8", "replace") if r and r.returncode == 0 else ""
        if not out and self.kind in ("unversioned", "added"):
            return {i: "add" for i in range(1, count + 1)}
        marks = {}
        for m in re.finditer(r"^@@ -\d+(?:,(\d+))? \+(\d+)(?:,(\d+))? @@", out, re.M):
            old = int(m.group(1)) if m.group(1) is not None else 1
            start = int(m.group(2))
            new = int(m.group(3)) if m.group(3) is not None else 1
            if new == 0:
                marks.setdefault(max(1, start), "del")
            else:
                for i in range(start, start + new):
                    marks[i] = "add" if old == 0 else "mod"
        return marks

    def diff_lines(self) -> list:
        try:
            out = subprocess.run(self.diff, cwd=self.cwd, capture_output=True, timeout=10).stdout
        except (OSError, subprocess.TimeoutExpired):
            out = b""
        lexer = lexer_for(path=self.path)
        lines, old, new = [], 0, 0
        noise = ("diff --git", "index ", "--- ", "+++ ", "new file", "deleted file", "similarity",
                 "rename ", "old mode", "new mode", "\\ No newline")
        for ln in clean(out.decode("utf-8", "replace")).rstrip("\n").split("\n"):
            if ln.startswith(noise) or (not ln and not lines):
                continue
            if ln.startswith("@@"):
                m = re.match(r"@@ -(\d+)(?:,\d+)? \+(\d+)", ln)
                if m:
                    old, new = int(m.group(1)), int(m.group(2))
                if lines:
                    lines.append(Line([]))
                lines.append(Line([(" " + ln, St(fg=C["hunk"], italic=True))], bg=C["hunk_bg"]))
                continue
            tag, body = ln[:1], ln[1:]
            segs = highlight(body, lexer)[0] if body else []
            if tag == "+":
                lines.append(Line(segs, bg=C["add_bg"], mark="add", num=new))
                new += 1
            elif tag == "-":
                lines.append(Line(segs, bg=C["del_bg"], mark="del", num=old))
                old += 1
            else:
                lines.append(Line(segs, num=new))
                old += 1
                new += 1
        return lines or [Line([(f"No changes against {self.rev_name}", DIM)])]

    def lines(self, width: int) -> list:
        """The document as display lines for a text area `width` columns wide."""
        key = (width, self.show_diff, self.raw, self.wrap)
        if key in self.cache:
            return self.cache[key]
        if self.error:
            result = [Line([(self.error, DIM)])]
        elif self.show_diff:
            if self._diff is None:
                self._diff = self.diff_lines()
            result = self._diff
        elif self.type == "binary":
            result = []
        elif self.type == "markdown" and not self.raw:
            result = md_render(self.text, width, os.path.dirname(self.path))
        else:
            if self.tokens is None:
                self.tokens = highlight(self.text, self.lexer)
                self.marks = self.gutter_marks(len(self.tokens))
            result = []
            for i, segs in enumerate(self.tokens, start=1):
                mark = self.marks.get(i)
                if self.wrap:
                    for k, part in enumerate(wrap_chars(segs, width)):
                        result.append(Line(part, mark=mark, num=i if k == 0 else None))
                else:
                    result.append(Line(segs, mark=mark, num=i))
            if self.truncated:
                result.append(Line([(f"… truncated at {human(TEXT_LIMIT)}", DIM)]))
        self.cache[key] = result
        return result

    def buffer_shown(self) -> bool:
        return self.ed is not None and not self.show_diff

    def max_num(self) -> int:
        if self.buffer_shown():
            return len(self.ed.lines)
        if self.show_diff:
            if self._diff is None:
                self._diff = self.diff_lines()
            return max([l.num or 0 for l in self._diff] + [1])
        return self.text.count("\n") + 1 if self.text is not None else 1

    def numbered(self) -> bool:
        return not (self.type == "markdown" and not self.raw) or self.show_diff or self.buffer_shown()

    def mode_name(self) -> str:
        if self.show_diff:
            return "Diff" if self.rev == "HEAD" else f"Diff vs {self.rev_name}"
        if self.buffer_shown():
            return "Editing" if self.editing else ""
        if self.type == "markdown":
            return "Source" if self.raw else "Preview"
        return {"image": "Image", "binary": "Binary"}.get(self.type, "")

    def language(self) -> str:
        if self.type == "image":
            return self.ext[1:].upper()
        if self.lexer is not None:
            return self.lexer.name
        return "Markdown" if self.type == "markdown" else "Text" if self.type == "text" else ""

    def prepare_image(self) -> tuple:
        if self.gfx is None:
            png = to_png(self.path)
            size = png_size(png) if png else None
            self.gfx = (next(_image_ids), png, *size) if size else (None, None, 0, 0)
        return self.gfx


# ---------------------------------------------------------------- editing

TAB_STOP = 4
OPENERS = {"(": ")", "[": "]", "{": "}"}
COLON_INDENT = {"Python", "Python 2.x", "YAML", "Nim", "CoffeeScript", "Cython", "GDScript"}
_versions = [0]


def next_version() -> int:
    _versions[0] += 1
    return _versions[0]


def chw(ch: str, col: int) -> int:
    """Display width of `ch` drawn at column `col`."""
    if ch == "\t":
        return TAB_STOP - col % TAB_STOP
    if ord(ch) < 32 or ch == "\x7f":
        return 1
    return cw(ch)


def to_col(s: str, i: int) -> int:
    """Display column of index `i` in `s`."""
    if s.isascii() and "\t" not in s:
        return min(i, len(s))
    c = 0
    for ch in s[:i]:
        c += chw(ch, c)
    return c


def from_col(s: str, col: int) -> int:
    """Index of the character at display column `col` (len(s) past the end)."""
    c = 0
    for i, ch in enumerate(s):
        w = chw(ch, c)
        if c + w > col:
            return i
        c += w
    return len(s)


def doff(s: str, i: int) -> int:
    """Offset of index `i` of `s` in its expanded (display) string."""
    if "\t" not in s:
        return i
    c = n = 0
    for ch in s[:i]:
        w = chw(ch, c)
        c += w
        n += w if ch == "\t" else 1
    return n


def expand(segs: list) -> list:
    """Raw text segments -> display segments: tabs to spaces, controls to pictures."""
    out, col = [], 0
    for text, st in segs:
        if "\t" not in text and text.isprintable():
            out.append((text, st))
            col += strw(text)
            continue
        buf = []
        for ch in text:
            if ch == "\t":
                n = TAB_STOP - col % TAB_STOP
                buf.append(" " * n)
                col += n
                continue
            o = ord(ch)
            if o < 32:
                ch = chr(0x2400 + o)
            elif o == 127:
                ch = "␡"
            buf.append(ch)
            col += cw(ch)
        out.append(("".join(buf), st))
    return out


def is_word(ch: str) -> bool:
    return ch.isalnum() or ch == "_"


def detect_indent(lines: list) -> str:
    """The file's indent unit: a tab, or 2, 4 or 8 spaces (4 when unsure)."""
    tabs = spaces = 0
    widths = set()
    for ln in lines[:2000]:
        if ln.startswith("\t"):
            tabs += 1
        elif ln.startswith(" ") and ln.strip() and not ln.lstrip().startswith("*"):
            spaces += 1
            widths.add(len(ln) - len(ln.lstrip(" ")))
    if tabs > spaces:
        return "\t"
    small = min((w for w in widths if w >= 2), default=4)
    return " " * (small if small in (2, 4, 8) else 4)


def comment_prefix(lexer: object) -> "str | None":
    """The line comment for a language, or None."""
    if lexer is None:
        return None
    names = {a.lower() for a in getattr(lexer, "aliases", [])} | {lexer.name.lower()}
    if names & {"python", "py", "python3", "bash", "sh", "zsh", "shell", "yaml", "toml", "ruby", "rb",
                "perl", "make", "makefile", "docker", "dockerfile", "r", "nix", "cmake", "elixir",
                "powershell", "ini", "cfg", "fish", "tcl", "julia", "nim", "coffeescript", "properties",
                "conf", "terraform", "hcl", "graphql", "gitignore", "dotenv"}:
        return "# "
    if names & {"lua", "sql", "haskell", "hs", "elm", "ada", "vhdl", "postgresql", "mysql", "sqlite3"}:
        return "-- "
    if names & {"vim", "viml"}:
        return '" '
    if names & {"lisp", "clojure", "clj", "scheme", "elisp", "emacs-lisp", "common-lisp", "racket"}:
        return ";; "
    if names & {"html", "xml", "markdown", "md", "css", "json", "text", "rst", "tex", "latex"}:
        return None
    return "// "


# Copy and paste. The viewer runs where the Rex server runs, which may be
# another machine, so copying also goes through the terminal (OSC 52).
COPY_CMDS = (["pbcopy"], ["wl-copy"], ["xclip", "-selection", "clipboard"], ["xsel", "-ib"])
PASTE_CMDS = (["pbpaste"], ["wl-paste", "-n"], ["xclip", "-selection", "clipboard", "-o"], ["xsel", "-ob"])


def osc52(text: str) -> str:
    return "\x1b]52;c;" + base64.b64encode(text.encode("utf-8")).decode() + "\x1b\\"


def clipboard_set(text: str):
    for cmd in COPY_CMDS:
        if shutil.which(cmd[0]):
            try:
                subprocess.run(cmd, input=text.encode("utf-8"), timeout=3)
            except (OSError, subprocess.TimeoutExpired):
                pass
            return


def clipboard_get() -> str:
    for cmd in PASTE_CMDS:
        if shutil.which(cmd[0]):
            try:
                out = subprocess.run(cmd, capture_output=True, timeout=3).stdout
                return out.decode("utf-8", "replace")
            except (OSError, subprocess.TimeoutExpired):
                return ""
    return ""


class Buffer:
    """A file being edited: its lines, a caret, a selection and undo history.

    Positions are (row, index) pairs into `lines`; display columns (tabs,
    wide characters) are worked out only when drawing and moving vertically.
    """

    def __init__(self, text: str, lexer: object = None):
        self.crlf = "\r\n" in text and text.count("\r\n") * 2 >= text.count("\n")
        if self.crlf:
            text = text.replace("\r\n", "\n")
        self.final_nl = text.endswith("\n")
        if self.final_nl:
            text = text[:-1]
        self.lines = text.split("\n")
        self.row = self.col = 0
        self.goal = None    # display column kept while moving up and down
        self.anchor = None  # the other end of the selection
        self.undo, self.redo = [], []
        self.last, self.last_at = None, 0.0
        self.version = self.saved = next_version()
        self.unit = detect_indent(self.lines)
        self.colon = bool(lexer) and lexer.name in COLON_INDENT
        self.tokens = None
        self.marks = {}
        self.base = None    # the lines at HEAD
        self.stale = 1.0    # when tokens and marks went out of date (0: up to date)
        self.conflict = False

    @property
    def dirty(self) -> bool:
        return self.version != self.saved

    def text(self) -> str:
        return "\n".join(self.lines)

    def selection(self) -> "tuple | None":
        if self.anchor is None or self.anchor == (self.row, self.col):
            return None
        return tuple(sorted([self.anchor, (self.row, self.col)]))

    def get(self, a: tuple, b: tuple) -> str:
        (r1, c1), (r2, c2) = a, b
        if r1 == r2:
            return self.lines[r1][c1:c2]
        return "\n".join([self.lines[r1][c1:]] + self.lines[r1 + 1:r2] + [self.lines[r2][:c2]])

    def selected_text(self) -> str:
        s = self.selection()
        return self.get(*s) if s else ""

    def sel_rows(self) -> tuple:
        """First and last row touched by the selection (or the caret's row)."""
        s = self.selection()
        if not s:
            return self.row, self.row
        r1, r2 = s[0][0], s[1][0]
        if s[1][1] == 0 and r2 > r1:  # a selection ending at a line start excludes that line
            r2 -= 1
        return r1, r2

    # -- undo ----------------------------------------------------------------

    def snapshot(self, kind: "str | None" = None):
        """Call before a change. Runs of typing or deleting undo together."""
        now = time.time()
        if not (kind and kind == self.last and now - self.last_at < 1.5):
            self.undo.append((list(self.lines), self.row, self.col, self.version))
            del self.undo[:-500]
        self.redo.clear()
        self.last, self.last_at = kind, now
        self.version = next_version()
        self.stale = now

    def _swap(self, src: list, dst: list) -> bool:
        if not src:
            return False
        dst.append((list(self.lines), self.row, self.col, self.version))
        lines, self.row, self.col, self.version = src.pop()
        self.lines = list(lines)
        self.anchor = self.goal = self.last = None
        self.stale = time.time()
        return True

    def undo_(self) -> bool:
        return self._swap(self.undo, self.redo)

    def redo_(self) -> bool:
        return self._swap(self.redo, self.undo)

    # -- moving --------------------------------------------------------------

    def move_to(self, row: int, col: int, select: bool = False, keep_goal: bool = False):
        if select:
            if self.anchor is None:
                self.anchor = (self.row, self.col)
        else:
            self.anchor = None
        self.row = max(0, min(row, len(self.lines) - 1))
        self.col = max(0, min(col, len(self.lines[self.row])))
        if not keep_goal:
            self.goal = None

    def vertical(self, n: int, select: bool = False):
        if self.goal is None:
            self.goal = to_col(self.lines[self.row], self.col)
        row = max(0, min(self.row + n, len(self.lines) - 1))
        if row == self.row and n:  # past the first or last line: to its edge
            col = 0 if n < 0 else len(self.lines[row])
        else:
            col = from_col(self.lines[row], self.goal)
        self.move_to(row, col, select, keep_goal=True)

    def horizontal(self, n: int, select: bool = False, word: bool = False) -> None:
        s = self.selection()
        if s and not select and not word:  # collapse the selection to that side
            return self.move_to(*(s[0] if n < 0 else s[1]))
        r, c = self.row, self.col
        if word:
            r, c = self.word_left(r, c) if n < 0 else self.word_right(r, c)
        elif n < 0:
            if c > 0:
                c -= 1
            elif r > 0:
                r, c = r - 1, len(self.lines[r - 1])
        elif c < len(self.lines[r]):
            c += 1
        elif r + 1 < len(self.lines):
            r, c = r + 1, 0
        self.move_to(r, c, select)

    def word_left(self, r: int, c: int) -> tuple:
        if c == 0:
            return (r - 1, len(self.lines[r - 1])) if r > 0 else (r, c)
        s = self.lines[r]
        while c > 0 and s[c - 1].isspace():
            c -= 1
        if c > 0:
            w = is_word(s[c - 1])
            while c > 0 and not s[c - 1].isspace() and is_word(s[c - 1]) == w:
                c -= 1
        return r, c

    def word_right(self, r: int, c: int) -> tuple:
        s = self.lines[r]
        if c == len(s):
            return (r + 1, 0) if r + 1 < len(self.lines) else (r, c)
        while c < len(s) and s[c].isspace():
            c += 1
        if c < len(s):
            w = is_word(s[c])
            while c < len(s) and not s[c].isspace() and is_word(s[c]) == w:
                c += 1
        return r, c

    def home(self, select: bool = False):
        """To the first non-blank character, then to the line start."""
        s = self.lines[self.row]
        first = len(s) - len(s.lstrip())
        self.move_to(self.row, 0 if self.col == first else first, select)

    def end(self, select: bool = False):
        self.move_to(self.row, len(self.lines[self.row]), select)

    def select_all(self):
        self.anchor = (0, 0)
        self.row, self.col = len(self.lines) - 1, len(self.lines[-1])

    def select_word(self, r: int, c: int):
        s = self.lines[r]
        a = b = c
        if c < len(s) and is_word(s[c]) or c > 0 and is_word(s[c - 1]):
            while a > 0 and is_word(s[a - 1]):
                a -= 1
            while b < len(s) and is_word(s[b]):
                b += 1
        elif c < len(s):
            b = c + 1
        self.anchor = (r, a)
        self.row, self.col, self.goal = r, b, None

    # -- changing ------------------------------------------------------------

    def delete(self, a: tuple, b: tuple):
        (r1, c1), (r2, c2) = a, b
        self.lines[r1:r2 + 1] = [self.lines[r1][:c1] + self.lines[r2][c2:]]
        self.row, self.col = r1, c1
        self.anchor = self.goal = None

    def insert(self, text: str):
        """Insert at the caret, replacing the selection. No undo snapshot."""
        s = self.selection()
        if s:
            self.delete(*s)
        parts = text.split("\n")
        line = self.lines[self.row]
        head, tail = line[:self.col], line[self.col:]
        if len(parts) == 1:
            self.lines[self.row] = head + text + tail
            self.col += len(text)
        else:
            self.lines[self.row:self.row + 1] = [head + parts[0]] + parts[1:-1] + [parts[-1] + tail]
            self.row += len(parts) - 1
            self.col = len(parts[-1])
        self.anchor = self.goal = None

    def type(self, text: str):
        self.snapshot("type" if len(text) == 1 else None)  # a run of typing undoes as one
        self.insert(text)

    def newline(self):
        """Enter, with IntelliJ-style indentation."""
        self.snapshot()
        s = self.selection()
        if s:
            self.delete(*s)
        line = self.lines[self.row]
        before, after = line[:self.col], line[self.col:].lstrip(" \t")
        indent = re.match(r"[ \t]*", before).group()
        last = before.rstrip()[-1:]
        extra = self.unit if last in OPENERS or (last == ":" and self.colon) else ""
        if extra and last in OPENERS and after[:1] == OPENERS[last]:  # between brackets: open a block
            new = [before, indent + extra, indent + after]
        else:
            new = [before, indent + extra + after]
        self.lines[self.row:self.row + 1] = new
        self.row, self.col = self.row + 1, len(indent + extra)
        self.anchor = self.goal = None

    def backspace(self, word: bool = False) -> None:
        s = self.selection()
        if s:
            self.snapshot()
            return self.delete(*s)
        r, c = self.row, self.col
        if r == 0 and c == 0:
            return
        if word:
            a = self.word_left(r, c)
        elif c == 0:
            a = (r - 1, len(self.lines[r - 1]))
        elif self.unit != "\t" and not self.lines[r][:c].strip(" "):  # in the indent: back one level
            a = (r, c - ((c - 1) % len(self.unit) + 1))
        else:
            a = (r, c - 1)
        self.snapshot("del")
        self.delete(a, (r, c))

    def delete_forward(self, word: bool = False) -> None:
        s = self.selection()
        if s:
            self.snapshot()
            return self.delete(*s)
        r, c = self.row, self.col
        if word:
            b = self.word_right(r, c)
        elif c < len(self.lines[r]):
            b = (r, c + 1)
        elif r + 1 < len(self.lines):
            b = (r + 1, 0)
        else:
            return
        self.snapshot("fwd")
        self.delete((r, c), b)

    def kill_line(self):
        """Ctrl+K: delete to the end of the line, or join the next one."""
        r, c = self.row, self.col
        if c < len(self.lines[r]):
            self.snapshot()
            self.delete((r, c), (r, len(self.lines[r])))
        elif r + 1 < len(self.lines):
            self.snapshot()
            self.delete((r, c), (r + 1, 0))

    def delete_to_start(self):
        if self.col:
            self.snapshot()
            self.delete((self.row, 0), (self.row, self.col))

    def shift_col(self, r: int, at: int, delta: int):
        """Keep the caret and anchor in place when row `r` changes at `at`."""
        if self.row == r and self.col >= at:
            self.col = max(at, self.col + delta)
        if self.anchor and self.anchor[0] == r and self.anchor[1] >= at:
            self.anchor = (r, max(at, self.anchor[1] + delta))

    def indent(self, out: bool = False) -> None:
        """Tab and Shift+Tab: indent at the caret, or (un)indent the selected lines."""
        s = self.selection()
        if not s and not out:
            self.snapshot()
            if self.unit == "\t":
                return self.insert("\t")
            n = len(self.unit)
            return self.insert(" " * (n - to_col(self.lines[self.row], self.col) % n))
        r1, r2 = self.sel_rows()
        self.snapshot()
        for r in range(r1, r2 + 1):
            line = self.lines[r]
            if out:
                k = 1 if line.startswith("\t") else min(len(self.unit.replace("\t", "    ")),
                                                          len(line) - len(line.lstrip(" ")))
                if k:
                    self.lines[r] = line[k:]
                    self.shift_col(r, 0, -k)
            elif line.strip():
                self.lines[r] = self.unit + line
                self.shift_col(r, 0, len(self.unit))

    def move_lines(self, n: int):
        """Alt+Shift+Up/Down: move the current or selected lines."""
        r1, r2 = self.sel_rows()
        if n < 0 and r1 == 0 or n > 0 and r2 == len(self.lines) - 1:
            return
        self.snapshot()
        block = self.lines[r1:r2 + 1]
        del self.lines[r1:r2 + 1]
        self.lines[r1 + n:r1 + n] = block
        self.row += n
        if self.anchor:
            self.anchor = (self.anchor[0] + n, self.anchor[1])

    def duplicate(self):
        """Duplicate the selection, or the line."""
        self.snapshot()
        s = self.selection()
        if s:
            text = self.get(*s)
            self.anchor = None
            self.row, self.col = s[1]
            self.insert(text)
        else:
            self.lines.insert(self.row + 1, self.lines[self.row])
            self.row += 1

    def toggle_comment(self, prefix: str):
        r1, r2 = self.sel_rows()
        rows = [r for r in range(r1, r2 + 1) if self.lines[r].strip()]
        if not rows:
            return
        mark = prefix.rstrip()
        self.snapshot()
        if all(self.lines[r].lstrip().startswith(mark) for r in rows):
            for r in rows:
                line = self.lines[r]
                k = len(line) - len(line.lstrip())
                rest = line[k + len(mark):]
                if rest.startswith(" ") and prefix.endswith(" "):
                    rest = rest[1:]
                self.lines[r] = line[:k] + rest
                self.shift_col(r, k, len(rest) - len(line) + k)
        else:
            k = min(len(self.lines[r]) - len(self.lines[r].lstrip()) for r in rows)
            for r in rows:
                self.lines[r] = self.lines[r][:k] + prefix + self.lines[r][k:]
                self.shift_col(r, k, len(prefix))
        if r1 == r2 and self.selection() is None:  # like IntelliJ: on to the next line
            self.vertical(1)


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


# ---------------------------------------------------------------- socket

def viewer_socket(block_id: str) -> str:
    """Where the viewer in `block_id` listens. Must match tree.py."""
    digest = hashlib.sha1(block_id.encode()).hexdigest()[:12]
    return os.path.join(tempfile.gettempdir(), f"frex-{digest}.sock")


def tree_socket(block_id: str) -> str:
    """Where the tree in `block_id` listens. Must match tree.py."""
    digest = hashlib.sha1(block_id.encode()).hexdigest()[:12]
    return os.path.join(tempfile.gettempdir(), f"frex-tree-{digest}.sock")


def tell(path: str, msg: dict):
    """Send one message to a socket, in the background; never blocks the UI."""
    def send():
        try:
            with socket.socket(socket.AF_UNIX, socket.SOCK_STREAM) as c:
                c.settimeout(1)
                c.connect(path)
                c.sendall((json.dumps(msg) + "\n").encode())
        except OSError:
            pass
    threading.Thread(target=send, daemon=True).start()


def serve(path: str, out: queue.Queue, wake: int):
    try:
        os.unlink(path)
    except FileNotFoundError:
        pass
    srv = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
    srv.bind(path)
    os.chmod(path, 0o600)
    srv.listen(8)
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
                os.write(wake, b"m")
            except (ValueError, OSError):
                pass


# Puts the split above the terminal back to the viewer's height. The Rex app
# lays out a split it didn't create itself at 50/50 when it first draws it,
# whatever ratio the server was given, so the viewer re-applies its height
# once it has been laid out.
FIX_SPLIT = """
local me, want = rex.args.b, rex.args.r
local function first(n) if n.block_id then return n.block_id end return first(n.split.before) end
local function find(n)
  if not n or not n.split then return nil end
  local s = n.split
  if s.direction == "vertical" and s.before.block_id == me then return s end
  return find(s.before) or find(s.after)
end
for _, w in ipairs(rex.session.view{}.windows or {}) do
  for _, l in ipairs(w.layers or {}) do
    local s = find(l.layout)
    if s then
      if math.abs((s.ratio or 0) - want) < 0.02 then return "ok" end
      rex.session.resize_pane{ direction = "vertical", before_block_id = me,
                               after_block_id = first(s.after), ratio = want }
      return "set"
    end
  end
end
"""
FIX_WINDOW = 10  # seconds after start during which the height is re-applied

# ---------------------------------------------------------------- input

KEYS = {
    "[A": "up", "[B": "down", "[C": "right", "[D": "left", "OA": "up", "OB": "down",
    "OC": "right", "OD": "left", "[5~": "pgup", "[6~": "pgdn", "[H": "home", "[F": "end",
    "[1~": "home", "[4~": "end", "[7~": "home", "[8~": "end", "OH": "home", "OF": "end",
    "[Z": "shift+tab", "[3~": "delete", "[2~": "insert", "OP": "f1", "OQ": "f2", "OR": "f3",
    "OS": "f4", "[P": "f1", "[Q": "f2", "[R": "f3", "[S": "f4", "[11~": "f1", "[12~": "f2",
    "[13~": "f3", "[14~": "f4",
}
# Legacy control characters, named like the kitty protocol names them.
CTRL = {chr(i): "ctrl+" + chr(96 + i) for i in range(1, 27)}
CTRL.update({"\r": "enter", "\n": "enter", "\t": "tab", "\x7f": "backspace", "\x08": "backspace",
             "\x00": "ctrl+space", "\x1f": "ctrl+/"})
U_NAMES = {27: "esc", 13: "enter", 9: "tab", 127: "backspace", 8: "backspace", 32: "space"}
MOD_BITS = ((4, "ctrl"), (2, "alt"), (1, "shift"), (8, "cmd"))  # kitty: super is Cmd
CSI_U = re.compile(r"\[(\d+)(?::\d*)*(?:;(\d+)(?::\d+)?)?(?:;[\d:]*)?u$")
CSI_MOD = re.compile(r"\[(\d*);(\d+)(?::\d+)?([A-HPQRS~])$")
CSI = re.compile(r"\x1b\[[0-?]*[ -/]*[@-~]|\x1bO[@-~]")


def key_name(mods: int, base: str) -> str:
    """kitty modifier value + key -> "ctrl+alt+shift+cmd+key" (in that order)."""
    bits = mods - 1
    if base == "space" and not bits & ~1:
        return " "
    if bits == 1 and len(base) == 1 and base.isalpha():  # Shift+letter, if a layout reports it so
        return base.upper()
    return "+".join([n for b, n in MOD_BITS if bits & b] + [base])
MOUSE = re.compile(r"\x1b\[<(\d+);(\d+);(\d+)([Mm])")
STRING_END = re.compile(r"\x07|\x1b\\")
OSC = re.compile(r"\x1b\](\d+);([^\x07\x1b]*)(?:\x07|\x1b\\)")


def parse_keys(buf: str) -> tuple:
    """Split terminal input into events. Returns (events, unparsed tail)."""
    events, i = [], 0
    while i < len(buf):
        ch = buf[i]
        if ch != "\x1b":
            events.append(CTRL.get(ch, ch))
            i += 1
            continue
        if i + 1 == len(buf):
            return events, buf[i:]  # maybe the start of a sequence
        if buf[i + 1] in "]_P^X":  # OSC, APC (images), DCS, PM, SOS: replies, not keys
            end = STRING_END.search(buf, i + 2)
            if not end:
                return events, buf[i:]
            m = OSC.match(buf, i)
            if m:
                events.append(("osc", int(m.group(1)), m.group(2)))
            i = end.end()
            continue
        if buf.startswith("\x1b[200~", i):  # bracketed paste
            end = buf.find("\x1b[201~", i + 6)
            if end < 0:
                return events, buf[i:]
            events.append(("paste", buf[i + 6:end].replace("\r\n", "\n").replace("\r", "\n")))
            i = end + 6
            continue
        m = MOUSE.match(buf, i)
        if m:
            b, x, y, kind = int(m.group(1)), int(m.group(2)) - 1, int(m.group(3)) - 1, m.group(4)
            events.append(("mouse", b, x, y, kind == "M"))
            i = m.end()
            continue
        m = CSI.match(buf, i)
        if m:
            seq = m.group()[1:]
            scheme = re.match(r"\[\?997;([12])n$", seq)  # Rex's light/dark scheme
            if scheme:
                events.append(("scheme", scheme.group(1) == "2"))
                i = m.end()
                continue
            i = m.end()
            if re.match(r"\[\?[\d;]*c$", seq) or re.match(r"\[\?[\d;]*u$", seq):  # DA, kitty flags
                continue
            if seq in ("[I", "[O"):  # focus reporting: the pane gained or lost focus
                events.append(("focus", seq == "[I"))
                continue
            u = CSI_U.match(seq)
            if u:  # kitty keyboard protocol
                code, mods = int(u.group(1)), int(u.group(2) or 1)
                base = U_NAMES.get(code)
                if base is None and 32 < code < 0x110000 and not 0xE000 <= code <= 0xF8FF:
                    base = chr(code)
                if base:
                    events.append(key_name(mods, base))
                continue
            f = CSI_MOD.match(seq)
            if f:  # arrows, Home, PgUp, F-keys... with modifiers
                base = KEYS.get("[" + (f.group(1) + "~" if f.group(3) == "~" else f.group(3)))
                if base:
                    events.append(key_name(int(f.group(2)), base))
                continue
            events.append(KEYS.get(seq, seq))
            continue
        if re.fullmatch(r"\x1b[\[O][0-?]*[ -/]*", buf[i:]):  # a sequence still arriving
            return events, buf[i:]
        if buf[i + 1] == "\x1b":  # Esc pressed twice
            events.append("esc")
            i += 1
            continue
        nxt = buf[i + 1]  # Option/Alt + key: not Esc
        events.append("alt+" + CTRL.get(nxt, nxt))
        i += 2
    return events, ""


# ---------------------------------------------------------------- app


# ⌘ and ⌃ both work for these; Rex passes ⌘S ⌘Z ⇧⌘Z on with frex's bindings.
HELP_EDIT = [
    ("⌘S ⌃S", "save"),
    ("⌘Z ⌃Z  ⇧⌘Z ⌃Y", "undo / redo"),
    ("⌃C ⌃X  ⌘V ⌃V", "copy, cut (line if none), paste"),
    ("⇧ + move, drag", "select; double-click a word"),
    ("⌥← ⌥→  ⌥⌫", "by word, delete word"),
    ("home end  ⌃A ⌃E", "line start / end"),
    ("⌃home ⌃end", "file start / end"),
    ("tab ⇧tab", "indent / outdent"),
    ("⌃D", "duplicate line or selection"),
    ("⌃/", "comment / uncomment"),
    ("⌥⇧↑ ⌥⇧↓", "move lines"),
    ("⌃K ⌃U", "delete to line end / start"),
    ("⌃F  ⌃G ⇧⌃G", "find, next, previous"),
    ("⌃PgUp ⌃PgDn", "switch tabs"),
    ("esc", "stop editing"),
]


# ---------------------------------------------------------------- $EDITOR

def user_editor() -> str:
    """Your editor, if you've set one: $VISUAL, then $EDITOR (git's order)."""
    return (os.environ.get("VISUAL") or os.environ.get("EDITOR") or "").strip()


def external_editor() -> str:
    """The editor e and Enter use instead of the built-in one, or "".

    Opt-in: external_editor = true in setup{} (FREX_EXTERNAL_EDITOR=1), and
    only with $EDITOR or $VISUAL set. E uses $EDITOR either way.
    """
    if os.environ.get("FREX_EXTERNAL_EDITOR") != "1":
        return ""
    return user_editor()


# How editors take "open at line N".
PLUS_LINE = {"vi", "vim", "nvim", "gvim", "mvim", "view", "nano", "pico", "emacs", "emacsclient",
             "micro", "kak", "joe", "jed", "mg", "ne", "ed", "ex", "vis", "amp"}
COLON_LINE = {"hx", "helix", "subl", "zed", "mate"}
GOTO_LINE = {"code", "code-insiders", "codium", "cursor", "windsurf"}


def editor_args(editor: str, path: str, line: int) -> list:
    """The arguments after the editor command to open `path` at `line`."""
    try:
        word = shlex.split(editor)[0]
    except (ValueError, IndexError):
        word = editor
    name = os.path.basename(word)
    if line and line > 1:
        if name in PLUS_LINE:
            return [f"+{line}", path]
        if name in COLON_LINE:
            return [f"{path}:{line}"]
        if name in GOTO_LINE:
            return ["-g", f"{path}:{line}"]
    return [path]


class App:
    def __init__(self, sock: str, height: "float | None" = None):
        self.sock = sock
        self.keys = keys.KeyMap("viewer")
        self.height = height
        self.fix_until = time.time() + FIX_WINDOW
        self.docs = []
        self.cur = 0
        self.focused = False  # Rex reports focus changes (mode 1004), not the state up front
        self.tree_block = None  # the tree that last sent us a file
        self.revealed = None    # the path the tree was last told about
        self.inbox = queue.Queue()
        self.wake_r, self.wake_w = os.pipe()
        self.tab_hits = []
        self.query = ""
        self.prompt = None
        self.confirm = None    # (question, fn(answer)) shown in the status bar
        self.quitting = False
        self.caret = None      # where the terminal cursor goes, (row, col)
        self.drag = False
        self.last_click = (0.0, None)
        self.line_copy = None  # a whole line copied with nothing selected
        self.help = False
        self.msg, self.msg_at = "", 0
        self.placed = None
        self.dirty = True
        self.resized = False
        self.decoder = codecs.getincrementaldecoder("utf-8")("replace")
        self.pending = ""
        self.out = sys.stdout.buffer
        self.term_bg = self.term_fg = self.term_light = None
        self.theme_key = None
        self.early = []        # key presses that arrived with the colour replies
        self.last_query = 0
        self.fd = sys.stdin.fileno()
        self.code = CodeWatch()
        threading.Thread(target=serve, args=(sock, self.inbox, self.wake_w), daemon=True).start()
        signal.signal(signal.SIGWINCH, self.on_winch)

    # -- terminal ----------------------------------------------------------

    def write(self, s: "str | bytes"):
        self.out.write(s.encode("utf-8", "replace") if isinstance(s, str) else s)

    def term_on(self):
        self.saved = termios.tcgetattr(self.fd)
        tty.setraw(self.fd)
        # Alternate screen, no autowrap, mouse with drags, scheme reports,
        # bracketed paste, and kitty keys (flag 1: Esc and Cmd keys get CSI u).
        self.write("\x1b[?1049h\x1b[?25l\x1b[?7l\x1b[?1000h\x1b[?1002h\x1b[?1006h\x1b[?2031h\x1b[?1004h"
                   "\x1b[?2004h\x1b[>1u")
        self.out.flush()
        self.detect_theme()
        for d in self.docs:
            d.gfx_sent = False
        self.placed = None
        self.dirty = True

    def term_off(self):
        try:
            self.write("\x1b_Ga=d,d=A,q=2\x1b\\\x1b[0m\x1b[<u\x1b[?2004l\x1b[?2031l\x1b[?1004l\x1b[?1006l\x1b[?1002l"
                       "\x1b[?1000l\x1b[?7h\x1b[0 q\x1b[?25h\x1b[?1049l")
            self.out.flush()
            termios.tcsetattr(self.fd, termios.TCSADRAIN, self.saved)
        except (OSError, termios.error):
            pass

    # -- theme -----------------------------------------------------------------

    # Colours only. The light/dark question (DSR 996) is asked once at start:
    # its answer looks exactly like a change notification, so asking it again
    # in reply to one would loop forever.
    COLOR_QUERY = "\x1b]10;?\x1b\\\x1b]11;?\x1b\\"
    SCHEME_QUERY = "\x1b[?996n"

    def detect_theme(self):
        """Ask Rex for its colours before the first frame (replies end at the DA reply)."""
        self.write(self.COLOR_QUERY + self.SCHEME_QUERY + "\x1b[c")
        self.out.flush()
        buf, end = "", time.time() + 1.0
        while time.time() < end and not re.search(r"\x1b\[\?[\d;]*c", buf):
            r, _, _ = select.select([self.fd], [], [], 0.05)
            if r:
                buf += self.decoder.decode(os.read(self.fd, 65536))
        rest = re.sub(r"\x1b\[\?[\d;]*c", "", buf, count=1)
        events, self.pending = parse_keys(self.pending + rest)
        for ev in events:
            if not self.theme_event(ev, redraw=False):
                self.early.append(ev)
        self.apply_theme()
        self.last_query = time.time()

    def query_colors(self):
        self.last_query = time.time()
        self.write(self.COLOR_QUERY)
        self.out.flush()

    def theme_event(self, ev: "str | tuple", redraw: bool = True) -> bool:
        """Handle colour replies and scheme changes. True if `ev` was one."""
        if not isinstance(ev, tuple) or ev[0] not in ("osc", "scheme"):
            return False
        if ev[0] == "scheme":
            self.term_light = ev[1]
            # The scheme changed: ask for the new colours (not the scheme again).
            self.query_colors()
        elif ev[1] in (10, 11):
            color = parse_color(ev[2])
            if ev[1] == 10:
                self.term_fg = color
            else:
                self.term_bg = color
        if redraw:
            self.apply_theme()
        return True

    def apply_theme(self):
        key = (self.term_bg, self.term_fg, self.term_light)
        if key == self.theme_key:
            return
        self.theme_key = key
        light = self.term_light if self.term_bg is None else None
        set_theme(self.term_bg, self.term_fg, light)
        for d in self.docs:
            d.cache, d._diff, d.tokens = {}, None, None
            if d.ed:
                d.ed.stale = d.ed.stale or 1.0
        self.dirty = True

    def size(self) -> tuple:
        try:
            rows, cols, xp, yp = struct.unpack("HHHH", fcntl.ioctl(self.fd, termios.TIOCGWINSZ, b"\0" * 8))
        except OSError:
            cols, rows = shutil.get_terminal_size()
            xp = yp = 0
        cell_w = xp / cols if xp and cols else 8
        cell_h = yp / rows if yp and rows else 16
        return max(cols, 10), max(rows, 4), cell_w, cell_h

    def on_winch(self, *_: object):
        debug("SIGWINCH")
        self.resized = True
        try:
            os.write(self.wake_w, b"w")
        except OSError:
            pass

    # -- helpers -----------------------------------------------------------

    def doc(self) -> "Doc | None":
        return self.docs[self.cur] if self.docs else None

    def say(self, text: str):
        self.msg, self.msg_at = text, time.time()
        self.dirty = True

    def body_rows(self) -> int:
        return self.size()[1] - 2

    def geometry(self, d: "Doc | None") -> tuple:
        """(gutter width, text width) for the body."""
        cols = self.size()[0]
        if d is None or not d.numbered() or d.type in ("image", "binary"):
            gw = 2
        else:
            gw = len(str(d.max_num())) + 4
        return gw, max(10, cols - gw - 1)

    def rex(self, *args: str) -> bool:
        rex, me = shutil.which("rex"), os.environ.get("REX_BLOCK")
        if rex and me:
            subprocess.Popen([rex, *args], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
            return True
        return False

    def fix_height(self):
        """Re-apply our height while the app is still settling the layout."""
        if self.height and time.time() < self.fix_until:
            self.rex("do", "-e", FIX_SPLIT, f"b={os.environ.get('REX_BLOCK')}", f"r={self.height}")

    def focus_tree(self):
        debug("focus_tree called")
        rex, me = shutil.which("rex"), os.environ.get("REX_BLOCK")
        if not (rex and me):
            return
        r = subprocess.run([rex, "block", "ls", "--json"], capture_output=True)
        try:
            d = json.loads(r.stdout)
        except ValueError:
            return
        blocks = d.get("blocks", []) if isinstance(d, dict) else d
        win = next((b.get("window_id") for b in blocks if b.get("block_id") == me), None)
        tree = next((b["block_id"] for b in blocks
                     if b.get("window_id") == win and b.get("label") == "Files"), None)
        if tree:
            self.rex("block", "focus", tree)
        else:
            self.say("No file tree in this tab")

    # -- messages ------------------------------------------------------------

    def receive(self):
        while True:
            try:
                msg = self.inbox.get_nowait()
            except queue.Empty:
                return
            if msg.get("tree"):
                self.tree_block = msg["tree"]
            if msg.get("op") == "base":
                self.set_base(msg)
                continue
            path = msg.get("path")
            if not path:
                continue
            for i, d in enumerate(self.docs):
                if d.path == path:
                    d.update(msg)
                    self.cur = i
                    break
            else:
                self.docs.append(Doc(msg))
                self.cur = len(self.docs) - 1
            self.revealed = path  # the tree chose this one: nothing to tell it
            line = msg.get("line")
            if line:  # Go to File with name:42
                self.go_to_line(self.doc(), int(line))
            self.dirty = True
            debug(f"message {msg.get('op')} focus={msg.get('focus')}")
            if msg.get("focus") or msg.get("op") == "edit":
                self.rex("block", "focus", os.environ.get("REX_BLOCK", ""))
            if msg.get("op") == "edit":
                self.edit(self.doc())

    def reveal_in_tree(self):
        """After a tab switch here, show the file in the tree too."""
        d = self.doc()
        path = d.path if d else None
        if path == self.revealed:
            return
        self.revealed = path
        if path and self.tree_block:
            tell(tree_socket(self.tree_block), {"op": "reveal", "path": path})

    def set_base(self, msg: dict):
        """The tree now compares with another revision: move open files under its root to it."""
        root = msg.get("root") or ""
        rev, name, files = msg.get("rev") or "HEAD", msg.get("rev_name") or "HEAD", msg.get("files")
        for d in self.docs:
            if not d.path.startswith(root.rstrip("/") + "/") or d.rev == rev:
                continue
            d.rev, d.rev_name = rev, name
            if files is not None:
                d.kind = files.get(d.path)
                if d.kind is None:
                    d.diff = None
                elif d.kind == "unversioned":
                    d.diff = [GIT, "diff", "--no-index", "--", "/dev/null", d.path]
                else:
                    d.diff = [GIT, "diff", "-M", rev, "--", d.path]
            if d.show_diff and not d.diff:
                d.show_diff = False
            # A restart rebuilds tabs from their message: keep it in step.
            d.msg = {**d.msg, "rev": msg.get("rev"), "rev_name": msg.get("rev_name"),
                     "kind": d.kind, "diff": d.diff}
            if d.ed:
                d.ed.base = d.head_lines()  # unsaved edits stay; their marks move
            d.reload()
        self.dirty = True

    # -- actions -------------------------------------------------------------

    def go_to_line(self, d: "Doc", line: int):
        if d.type == "markdown" and not d.raw and not d.ed:
            d.raw = True  # rendered Markdown has no line numbers
        d.show_diff = False
        d.wrap = False
        if d.ed:
            d.ed.move_to(line - 1, 0)
            d.ed.home()
        d.top = max(0, line - 1 - self.body_rows() // 3)

    def close(self, i: "int | None" = None, force: bool = False):
        i = self.cur if i is None else i
        if not self.docs:
            return
        d = self.docs[i]
        if d.ed and d.ed.dirty and not force:
            self.cur = i

            def answer(a: str):
                if a == "y" and self.save(d) or a == "n":
                    if d in self.docs:
                        self.close(self.docs.index(d), force=True)
            self.confirm = (f"Save changes to {d.name}?   y save · n discard · esc cancel", answer)
            return
        self.docs.pop(i)
        if d.gfx and d.gfx[0]:
            self.write(f"\x1b_Ga=d,d=I,i={d.gfx[0]},q=2\x1b\\")
        if self.cur >= len(self.docs) or i < self.cur:
            self.cur = max(0, self.cur - 1)

    def request_quit(self) -> "bool | None":
        n = sum(1 for d in self.docs if d.ed and d.ed.dirty)
        if not n:
            return False

        def answer(a: str):
            self.quitting = a == "y"
        self.confirm = (f"{n} file{'s' if n > 1 else ''} not saved. Close the viewer anyway?   "
                        "y close · esc cancel", answer)
        return None

    def edit(self, d: "Doc | None", at: "tuple | None" = None) -> None:
        """e, Enter, the tree's e: your $EDITOR if you opted in, else the editor here."""
        if d is not None and external_editor():
            return self.external_edit(at)
        self.start_edit(d, at)

    def external_edit(self, at: "tuple | None" = None) -> None:
        """Hand the file to $EDITOR in this pane, at the line you're on; reload after."""
        d = self.doc()
        if not d or d.type in ("image", "binary"):
            return self.say("Can't edit this file here; press o to open it in its app")
        if d.ed and d.ed.dirty:
            return self.say("Save your changes first (⌘S)")
        if at:
            line = at[0] + 1
        elif d.ed:
            line = d.ed.row + 1
        else:
            line = d.source_row(self.geometry(d)[1], d.cursor) + 1
        d.ed, d.editing = None, False
        editor = user_editor() or "vi"
        self.term_off()
        try:
            subprocess.run(["sh", "-c", editor + ' "$@"', "sh", *editor_args(editor, d.path, line)],
                           cwd=d.cwd)
        finally:
            self.term_on()
        d.reload()
        # Back where you were: the same tab and view (a diff stays a diff), the
        # highlight on the line you edited if the view shows file lines.
        if not d.show_diff and not d.wrap and (d.type == "text" or d.type == "markdown" and d.raw):
            d.cursor = line - 1
            self.move_cursor(0)  # clamps it and scrolls it into view
        self.dirty = True

    def start_edit(self, d: "Doc | None", at: "tuple | None" = None) -> None:
        """Edit `d` here. `at` is (row, display column) to put the caret at."""
        if d is None:
            return
        if d.ed is None:
            if d.type in ("image", "binary"):
                return self.say("Can't edit this file here; press o to open it in its app")
            row = d.source_row(self.geometry(d)[1], d.cursor)  # edit where the highlight is
            err = d.open_buffer()
            if err:
                return self.say(err)
            d.ed.move_to(row, 0)
            d.ed.home()
            if d.wrap or d.show_diff or d.type == "markdown" and not d.raw:
                d.top = max(0, row - 3)  # the view's rows weren't file lines
        if d.type == "markdown" and not d.raw:  # edit the source; Esc goes back to the preview
            d.raw, d.md_preview = True, True
        d.show_diff = d.wrap = False
        d.editing = True
        if at:
            r = max(0, min(at[0], len(d.ed.lines) - 1))
            d.ed.move_to(r, from_col(d.ed.lines[r], at[1]))
        d.ed.stale = d.ed.stale or 1.0
        self.ensure_visible(d)

    def stop_edit(self, d: "Doc"):
        d.editing = False
        if d.ed:
            d.cursor = d.ed.row  # the view's highlight carries on from the caret
        if d.ed and not d.ed.dirty:  # back to the plain view of the file on disk
            d.ed = None
            d.reload()
            if d.md_preview:  # it was a rendered preview before editing
                d.raw = d.md_preview = False
                d.top = 0

    def save(self, d: "Doc", force: bool = False) -> bool:
        """Write the buffer. Asks first if the file changed on disk. True if saved."""
        ed = d.ed
        if ed is None:
            return False
        if not force and d.stamp is not None and d.stamp_now() != d.stamp:
            def answer(a: str):
                if a == "y":
                    self.save(d, force=True)
            self.confirm = (f"{d.name} changed on disk. Overwrite it?   y overwrite · esc cancel", answer)
            return False
        text = ed.text() + ("\n" if ed.final_nl else "")
        if ed.crlf:
            text = text.replace("\n", "\r\n")
        try:
            with open(d.path, "w", encoding="utf-8", newline="") as f:
                f.write(text)
        except OSError as e:
            self.say(f"Can't save {d.name}: {e.strerror or e}")
            return False
        ed.saved, ed.last, ed.conflict = ed.version, None, False
        d.stamp, d.checked = d.stamp_now(), time.time()
        if d.kind == "deleted":
            d.kind = "modified"
        if not d.editing:  # saved from the view: show the file again
            self.stop_edit(d)
        self.say(f"Saved {d.name}")
        return True

    def copy(self, d: "Doc", cut: bool = False):
        ed = d.ed
        text = ed.selected_text()
        whole = not text
        if whole:  # nothing selected: the line, like IntelliJ
            text = ed.lines[ed.row] + "\n"
        clipboard_set(text)
        self.write(osc52(text))
        self.line_copy = text if whole else None
        if not cut:
            return
        ed.snapshot()
        if not whole:
            ed.delete(*ed.selection())
        elif len(ed.lines) > 1:
            del ed.lines[ed.row]
            ed.move_to(ed.row, ed.col)
        else:
            ed.lines[0] = ""
            ed.move_to(0, 0)

    def paste(self, d: "Doc", text: str):
        if not text:
            return
        ed = d.ed
        ed.snapshot()
        if text == self.line_copy and ed.selection() is None:  # a copied line goes above this one
            col = ed.col
            ed.col = 0
            ed.insert(text)
            ed.col = min(col, len(ed.lines[ed.row]))
        else:
            ed.insert(text)

    def ensure_visible(self, d: "Doc"):
        """Scroll so the caret is on screen."""
        ed = d.ed
        h = self.body_rows()
        _, tw = self.geometry(d)
        if ed.row < d.top:
            d.top = ed.row
        elif ed.row >= d.top + h:
            d.top = ed.row - h + 1
        c = to_col(ed.lines[ed.row], ed.col)
        if c < d.left:
            d.left = max(0, c - 8)
        elif c >= d.left + tw - 1:
            d.left = c - tw + min(8, tw // 2)

    def total(self, d: "Doc") -> int:
        """How many rows the current tab's content has."""
        if d.buffer_shown():
            return len(d.ed.lines)
        return len(d.lines(self.geometry(d)[1]))

    def move_cursor(self, n: int):
        """Move the view's highlighted line, scrolling to keep it on screen."""
        d = self.doc()
        if not d:
            return
        total, h = self.total(d), self.body_rows()
        d.cursor = max(0, min(d.cursor + n, total - 1))
        if d.cursor < d.top:
            d.top = d.cursor
        elif d.cursor >= d.top + h:
            d.top = d.cursor - h + 1

    def scroll(self, n: int):
        d = self.doc()
        if not d:
            return
        d.top = max(0, min(d.top + n, max(0, self.total(d) - self.body_rows())))

    def find(self, step: int = 1) -> None:
        d = self.doc()
        if not d or not self.query:
            return
        if d.buffer_shown():
            return self.find_in_buffer(d, step)
        _, tw = self.geometry(d)
        lines = d.lines(tw)
        q = self.query.lower()
        n = len(lines)
        for k in range(1, n + 1):
            i = (d.cursor + k * step) % n
            if q in "".join(t for t, _ in lines[i].segs).lower():
                d.top = max(0, min(i - 3, max(0, n - self.body_rows())))
                d.cursor = i
                return
        self.say(f"Not found: {self.query}")

    def find_in_buffer(self, d: "Doc", step: int):
        """Select the next match after the caret (or before it)."""
        ed, q = d.ed, self.query.lower()
        s = ed.selection()
        r, c = (s[1] if step > 0 else s[0]) if s else (ed.row, ed.col)
        n = len(ed.lines)
        for k in range(n + 1):
            i = (r + k * step) % n
            line = ed.lines[i].lower()
            if step > 0:
                j = line.find(q, c if k == 0 else 0)
            else:
                j = line.rfind(q, 0, c) if k == 0 else line.rfind(q)
            if j >= 0:
                ed.anchor = (i, j)
                ed.row, ed.col, ed.goal = i, j + len(q), None
                self.ensure_visible(d)
                if not d.editing:
                    d.top = max(0, i - 3)
                return
        self.say(f"Not found: {self.query}")

    # -- main loop -----------------------------------------------------------

    def run(self):
        self.term_on()
        if self.keys.errors:
            self.say(self.keys.errors[0])
        try:
            self.fix_height()
            while True:
                self.receive()
                if self.resized:
                    self.resized = False
                    self.dirty = True
                    self.fix_height()
                d = self.doc()
                if d and d.changed_on_disk():
                    self.dirty = True
                    if d.ed and d.ed.conflict:
                        self.say(f"{d.name} changed on disk; saving will ask before overwriting it")
                if d and d.ed and d.ed.stale and time.time() - d.ed.stale > 0.15:
                    d.refresh_buffer()
                    self.dirty = True
                if self.code.ready():
                    self.restart()
                self.reveal_in_tree()
                if self.keys.changed():
                    self.say(self.keys.errors[0] if self.keys.errors else "keys.conf loaded")
                if self.msg and time.time() - self.msg_at > 3:
                    self.msg = ""
                    self.dirty = True
                if self.dirty:
                    self.draw()
                    self.dirty = False
                if time.time() - self.last_query > 3:  # catch theme switches
                    self.query_colors()
                wait = 0.05 if d and d.ed and d.ed.stale else 0.5
                events, self.early = self.early + self.read_events(wait), []
                for ev in events:
                    debug(f"event {ev!r}")
                    if self.theme_event(ev):
                        continue
                    self.dirty = True
                    if self.handle(ev) is False or self.quitting:
                        return
        finally:
            self.term_off()

    # -- updating in place -----------------------------------------------------

    def restart(self):
        """Run the new version of this file, keeping the open tabs and unsaved edits."""
        inbox = []
        while not self.inbox.empty():
            inbox.append(self.inbox.get_nowait())
        docs = []
        for d in self.docs:
            ed = None
            if d.ed:
                ed = {"text": d.ed.text() if d.ed.dirty else None, "row": d.ed.row, "col": d.ed.col,
                      "crlf": d.ed.crlf, "final_nl": d.ed.final_nl, "editing": d.editing}
            docs.append(dict(d.msg, op="open", focus=False, mode="diff" if d.show_diff else "view",
                             top=d.top, raw=d.raw, wrap=d.wrap, ed=ed, cursor=d.cursor))
        state = {"docs": docs, "cur": self.cur, "query": self.query, "inbox": inbox,
                 "focused": self.focused, "tree_block": self.tree_block, "revealed": self.revealed}
        fd, path = tempfile.mkstemp(prefix="frex-viewer-", suffix=".json")
        with os.fdopen(fd, "w") as f:
            json.dump(state, f)
        self.term_off()
        os.execv(sys.executable, [sys.executable, os.path.abspath(__file__),
                                  "--socket", self.sock, "--restore", path])

    def restore(self, path: str):
        try:
            with open(path) as f:
                state = json.load(f)
            os.unlink(path)
        except (OSError, ValueError):
            return
        for msg in state.get("docs", []):
            d = Doc(msg)
            d.top, d.raw, d.wrap = msg.get("top", 0), msg.get("raw", False), msg.get("wrap", False)
            d.cursor = msg.get("cursor", d.top)
            st = msg.get("ed")
            if st and d.open_buffer() is None:
                ed = d.ed
                if st.get("text") is not None:
                    ed.lines = st["text"].split("\n")
                    ed.crlf, ed.final_nl = st.get("crlf", False), st.get("final_nl", True)
                    ed.version = next_version()
                ed.move_to(st.get("row", 0), st.get("col", 0))
                d.editing = st.get("editing", False)
            self.docs.append(d)
        self.cur = min(state.get("cur", 0), max(0, len(self.docs) - 1))
        self.query = state.get("query", "")
        self.focused = state.get("focused", False)
        self.tree_block = state.get("tree_block")
        self.revealed = state.get("revealed")
        for msg in state.get("inbox", []):
            self.inbox.put(msg)

    def read_events(self, timeout: float) -> list:
        r, _, _ = select.select([self.fd, self.wake_r], [], [], timeout)
        if self.wake_r in r:
            os.read(self.wake_r, 1024)
        if self.fd not in r:
            return []
        data = os.read(self.fd, 65536)
        if not data:
            raise SystemExit(0)
        if KEYLOG:
            with open(KEYLOG, "a") as f:
                f.write(f"{time.time():.3f} {data!r}\n")
        self.pending += self.decoder.decode(data)
        events, self.pending = parse_keys(self.pending)
        if self.pending:  # a lone ESC, or a sequence still arriving
            # Right after a query, a lone ESC is far more likely the start of a reply.
            wait = 0.25 if time.time() - self.last_query < 1 else 0.03
            r, _, _ = select.select([self.fd], [], [], wait)
            if r:
                self.pending += self.decoder.decode(os.read(self.fd, 65536))
                more, self.pending = parse_keys(self.pending)
                events += more
            if self.pending == "\x1b":
                events.append("esc")
                self.pending = ""
        return events

    # -- keys ------------------------------------------------------------------

    def handle(self, ev: "str | tuple") -> "bool | None":
        if self.confirm is not None:
            return self.handle_confirm(ev)
        if self.prompt is not None:
            return self.handle_prompt(ev)
        d = self.doc()
        if isinstance(ev, tuple):
            if ev[0] == "focus":
                self.focused = ev[1]
                self.dirty = True
                return None
            if ev[0] == "mouse":
                return self.mouse(*ev[1:])
            if ev[0] == "paste" and d and d.editing and d.buffer_shown():
                self.paste(d, ev[1])
                self.ensure_visible(d)
            return None
        if self.help:
            self.help = False
            return None
        if d and d.editing and d.buffer_shown():
            return self.edit_key(d, ev)
        page = max(1, self.body_rows() - 2)
        act = self.keys.get("space" if ev == " " else ev)
        if act == "quit":
            return self.request_quit()
        elif act == "back":
            self.focus_tree()
        elif act == "close":
            self.close()
        elif act == "down":
            self.move_cursor(1)
        elif act == "up":
            self.move_cursor(-1)
        elif act == "page_down":
            self.scroll(page)
            self.move_cursor(page)
        elif act == "page_up":
            self.scroll(-page)
            self.move_cursor(-page)
        elif act == "half_down":
            self.scroll(page // 2)
            self.move_cursor(page // 2)
        elif act == "half_up":
            self.scroll(-(page // 2))
            self.move_cursor(-(page // 2))
        elif act == "top" and d:
            d.top = 0
            d.cursor = 0
        elif act == "bottom":
            self.scroll(1 << 30)
            self.move_cursor(1 << 30)
        elif act == "scroll_right" and d and not d.wrap:
            d.left += 8
        elif act == "scroll_left" and d:
            d.left = max(0, d.left - 8)
        elif act == "next_tab" and self.docs:
            self.cur = (self.cur + 1) % len(self.docs)
        elif act == "prev_tab" and self.docs:
            self.cur = (self.cur - 1) % len(self.docs)
        elif act is None and isinstance(ev, str) and len(ev) == 1 and ev in "123456789" and self.docs:
            self.cur = min(int(ev), len(self.docs)) - 1
        elif act == "diff" and d:
            if not d.diff:
                self.say(f"No changes against {d.rev_name}")
            else:
                d.show_diff = not d.show_diff
                d.reload()
        elif act == "markdown" and d:
            if d.type == "markdown" and not d.ed:
                d.raw = not d.raw
                d.top = 0
        elif act == "wrap" and d and not d.buffer_shown():
            d.wrap = not d.wrap
            d.left = 0
            self.say("Soft wrap on" if d.wrap else "Soft wrap off")
        elif act == "edit":
            self.edit(d)
        elif act == "external_edit":
            self.external_edit()
        elif ev in ("cmd+s", "ctrl+s") and d and d.ed:
            self.save(d)
        elif act == "open_app" and d:
            if self.rex("open", d.path):
                self.say(f"Opening {d.name} in its default app")
        elif act == "reload" and d:
            if d.ed and d.ed.dirty:
                self.say("Not reloading: you have unsaved changes")
            else:
                d.ed = None
                d.reload()
        elif act == "find":
            self.prompt = ""
        elif act == "find_next":
            self.find(1)
        elif act == "find_prev":
            self.find(-1)
        elif act == "help":
            self.help = True
        return None

    def edit_key(self, d: "Doc", ev: str) -> "bool | None":
        """A key while editing. Names come from parse_keys: ctrl+alt+shift+cmd+key."""
        ed = d.ed
        shift = "shift+" in ev
        k = ev.replace("shift+", "") if len(ev) > 1 else ev
        page = max(1, self.body_rows() - 1)
        if k == "esc":
            return self.stop_edit(d)
        # moving
        if k in ("left", "right"):
            ed.horizontal(-1 if k == "left" else 1, shift)
        elif k in ("alt+left", "alt+right", "alt+b", "alt+f", "ctrl+left", "ctrl+right"):
            ed.horizontal(-1 if k in ("alt+left", "alt+b", "ctrl+left") else 1, shift, word=True)
        elif k in ("alt+up", "alt+down") and shift:
            ed.move_lines(-1 if k == "alt+up" else 1)
        elif k in ("up", "down"):
            ed.vertical(-1 if k == "up" else 1, shift)
        elif k in ("home", "cmd+left", "ctrl+a"):
            ed.home(shift)
        elif k in ("end", "cmd+right", "ctrl+e"):
            ed.end(shift)
        elif k in ("ctrl+home", "cmd+up"):
            ed.move_to(0, 0, shift)
        elif k in ("ctrl+end", "cmd+down"):
            ed.move_to(len(ed.lines) - 1, len(ed.lines[-1]), shift)
        elif k in ("pgup", "pgdn"):
            n = -page if k == "pgup" else page
            d.top = max(0, min(d.top + n, max(0, len(ed.lines) - self.body_rows())))
            ed.vertical(n, shift)
        elif k == "cmd+a":
            ed.select_all()
        # changing
        elif k in ("enter", "ctrl+j"):
            ed.newline()
        elif k == "tab":
            ed.indent(out=shift)
        elif k == "backspace":
            ed.backspace()
        elif k in ("alt+backspace", "ctrl+w", "ctrl+backspace"):
            ed.backspace(word=True)
        elif k in ("cmd+backspace", "ctrl+u"):
            ed.delete_to_start()
        elif k == "delete":
            ed.delete_forward()
        elif k in ("alt+delete", "alt+d"):
            ed.delete_forward(word=True)
        elif k == "ctrl+k":
            ed.kill_line()
        elif k in ("cmd+z", "ctrl+z"):
            if not (ed.redo_() if shift else ed.undo_()):
                self.say("Nothing to redo" if shift else "Nothing to undo")
        elif k == "ctrl+y":
            if not ed.redo_():
                self.say("Nothing to redo")
        elif k in ("cmd+c", "ctrl+c", "cmd+x", "ctrl+x"):
            self.copy(d, cut=k.endswith("x"))
        elif k in ("cmd+v", "ctrl+v"):
            self.paste(d, clipboard_get())
        elif k in ("cmd+d", "ctrl+d"):
            ed.duplicate()
        elif k in ("cmd+/", "ctrl+/"):
            prefix = comment_prefix(d.lexer)
            if prefix:
                ed.toggle_comment(prefix)
            else:
                self.say(f"No line comments in {d.language() or 'this file'}")
        # the rest
        elif k in ("cmd+s", "ctrl+s"):
            self.save(d)
        elif k in ("cmd+f", "ctrl+f"):
            sel = ed.selected_text()
            self.prompt = sel if sel and "\n" not in sel else ""
            return None
        elif k in ("f3", "ctrl+g", "cmd+g"):
            self.find(-1 if shift else 1)
        elif k in ("ctrl+pgdn", "alt+]") and self.docs:
            self.cur = (self.cur + 1) % len(self.docs)
            return None
        elif k in ("ctrl+pgup", "alt+[") and self.docs:
            self.cur = (self.cur - 1) % len(self.docs)
            return None
        elif k == "f1":
            self.help = True
            return None
        elif len(ev) == 1 and ev.isprintable():
            ed.type(ev)
        else:
            return None
        self.ensure_visible(d)
        return None

    def handle_prompt(self, ev: "str | tuple") -> "bool | None":
        if ev == "enter":
            self.query, self.prompt = self.prompt, None
            self.find(1)
        elif ev in ("esc", "ctrl+c"):
            self.prompt = None
        elif ev == "backspace":
            self.prompt = self.prompt[:-1]
        elif isinstance(ev, tuple) and ev[0] == "paste":
            self.prompt += ev[1].split("\n")[0]
        elif isinstance(ev, str) and len(ev) == 1 and ev.isprintable():
            self.prompt += ev
        return None

    def handle_confirm(self, ev: "str | tuple") -> "bool | None":
        if isinstance(ev, tuple):
            return None
        if ev in ("esc", "ctrl+c") or len(ev) == 1 and ev.lower() in "yn":
            _, fn = self.confirm
            self.confirm = None
            if ev not in ("esc", "ctrl+c"):
                fn(ev.lower())
        return None

    # -- mouse -----------------------------------------------------------------

    def text_hit(self, d: "Doc", x: int, y: int) -> "tuple | None":
        """(row, display column) in the file under a click, for edit buffers and plain text."""
        gw, _ = self.geometry(d)
        plain = not d.show_diff and not d.wrap and (d.type == "text" or d.type == "markdown" and d.raw)
        if d.buffer_shown() or plain:  # rows are file lines
            return d.top + y - 1, max(0, x - gw) + d.left
        return None

    def mouse(self, b: int, x: int, y: int, press: bool) -> "bool | None":
        cols, rows, _, _ = self.size()
        d = self.doc()
        motion = bool(b & 32)
        if motion:  # dragging a selection
            if self.drag and d and d.buffer_shown() and (b & 3) == 0:
                if y < 1:
                    self.scroll(-1)
                elif y >= rows - 1:
                    self.scroll(1)
                r, c = self.text_hit(d, x, max(1, min(y, rows - 2)))
                r = max(0, min(r, len(d.ed.lines) - 1))
                d.ed.move_to(r, from_col(d.ed.lines[r], c), select=True)
            return None
        if not press:
            self.drag = False
            if d and d.ed and d.ed.anchor == (d.ed.row, d.ed.col):
                d.ed.anchor = None
            return None
        if b & 64:  # wheel
            self.scroll(-3 if (b & 1) == 0 else 3)
            return None
        if y == 0:
            for x0, x1, i, cx in self.tab_hits:
                if x0 <= x < x1:
                    if (b & 3) == 1 or cx <= x <= cx + 1:
                        self.close(i)
                    else:
                        self.cur = i
                    return None
            return None
        if d and x == cols - 1 and 1 <= y < rows - 1:  # click on the scrollbar
            d.top = int((y - 1) / max(1, rows - 3) * max(0, self.total(d) - self.body_rows()))
            return None
        if not d or (b & 3) != 0 or not 1 <= y < rows - 1:
            return None
        hit = self.text_hit(d, x, y)
        if hit is None:
            return None
        if not (d.editing and d.buffer_shown()) and external_editor():
            # Your $EDITOR takes the whole pane, so a click (say, to focus the
            # pane) only moves the highlight; e opens the editor there.
            d.cursor = hit[0]
            return None
        if not (d.editing and d.buffer_shown()):  # a click in the text starts editing there
            self.start_edit(d, at=hit)
            if not d.editing:
                return None
        ed = d.ed
        r = max(0, min(hit[0], len(ed.lines) - 1))
        c = from_col(ed.lines[r], hit[1])
        now = time.time()
        double = now - self.last_click[0] < 0.4 and self.last_click[1] == (r, c)
        self.last_click = (now, (r, c))
        if double:
            ed.select_word(r, c)
        else:
            ed.move_to(r, c, select=bool(b & 4))  # shift-click extends
            if ed.anchor is None:
                ed.anchor = (r, c)
            self.drag = True
        return None

    # -- drawing -------------------------------------------------------------

    def draw(self):
        cols, rows, cell_w, cell_h = self.size()
        d = self.doc()
        out = ["\x1b[?2026h"]
        out.append(self.draw_tabs(cols))
        gfx = None
        self.caret = None
        if d is None:
            out += self.draw_empty(cols, rows)
        elif d.buffer_shown():
            out += self.draw_editor(d, cols, rows)
        elif d.type == "image" and not d.show_diff:
            if d.prepare_image()[0] is None:
                out += self.draw_message(cols, rows, [
                    ("Can't preview this file", St(fg=C["fg"])),
                    ("Press o to open it in its default app", DIM)])
            else:
                out += self.draw_blank_body(cols, rows)
                if not self.help:
                    gfx = self.place_image(d, cols, rows, cell_w, cell_h)
        elif d.type == "binary":
            out += self.draw_message(cols, rows, [
                (f"Binary file · {human(d.size)}", St(fg=C["fg"])),
                ("Press o to open it in its default app", DIM)])
        else:
            out += self.draw_body(d, cols, rows)
        out.append(self.draw_status(d, cols, rows))
        if self.help:
            out += self.draw_help(cols, rows)
        if self.placed and (gfx is None or self.help):
            out.append("\x1b_Ga=d,d=a,q=2\x1b\\")
            self.placed = None
        if gfx and not self.help:
            out.append(gfx)
        if self.caret and not self.help and self.prompt is None and self.confirm is None:
            y, x = self.caret  # the real cursor, as a blinking bar like IntelliJ's caret
            out.append(f"\x1b[{y + 1};{x + 1}H\x1b[5 q\x1b[?25h")
        else:
            out.append("\x1b[?25l")
        out.append("\x1b[?2026l")
        self.write("".join(out))
        self.out.flush()

    def row(self, y: int, segs: list, bg: tuple, cols: int) -> str:
        """One full-width row: segs clipped to cols, the rest filled with bg."""
        segs, used = clip(segs, 0, cols)
        parts = [f"\x1b[{y + 1};1H"]
        for text, st in segs:
            if st.link:
                parts.append(f"\x1b]8;;{st.link}\x1b\\{sgr(st, bg)}{text}\x1b]8;;\x1b\\")
            else:
                parts.append(sgr(st, bg) + text)
        if used < cols:
            parts.append(sgr(PLAIN, bg) + " " * (cols - used))
        return "".join(parts)

    def draw_tabs(self, cols: int) -> str:
        bar = C["bar"]
        self.tab_hits = []
        if not self.docs:
            return self.row(0, [("  Viewer", St(fg=C["bar_fg"], bg=bar))], bar, cols)
        labels, glyphs = [], []
        show_icons = icons.enabled()
        for i, d in enumerate(self.docs):
            name = ("Δ " if d.show_diff else "") + d.name + (" ●" if d.ed and d.ed.dirty else "")
            glyphs.append(icons.icon_for(d.name) if show_icons else None)
            labels.append(f"  {glyphs[-1][0] + ' ' if show_icons else ''}{name}  ")
        widths = [strw(l) + 2 for l in labels]  # + "× "
        start = 0
        while start < self.cur and sum(widths[start:self.cur + 1]) > cols - 4:
            start += 1
        segs, x = [], 0
        if start:
            segs.append(("‹", St(fg=C["bar_fg"], bg=bar)))
            x = 1
        for i in range(start, len(self.docs)):
            d = self.docs[i]
            active = i == self.cur
            fg = C.get(d.kind) or (C["heading"] if active else C["bar_fg"])
            bg = C["bg"] if active else bar
            st = St(fg=fg, bg=bg, bold=active, ul=C["accent"] if active else None)
            if glyphs[i]:  # the icon in its own colour, then the name
                segs.append(("  ", st))
                segs.append((glyphs[i][0], st._replace(fg=glyphs[i][1], bold=False)))
                segs.append((labels[i][3:], st))
            else:
                segs.append((labels[i], st))
            segs.append(("×", St(fg=C["dim"], bg=bg, ul=st.ul)))
            segs.append((" ", St(bg=bg, ul=st.ul)))
            self.tab_hits.append((x, x + widths[i], i, x + strw(labels[i])))
            x += widths[i]
            if x >= cols:
                break
        hint = "? help "
        if x + len(hint) + 2 < cols:
            segs.append((" " * (cols - x - len(hint)), St(bg=bar)))
            segs.append((hint, St(fg=C["dim"], bg=bar)))
        return self.row(0, segs, bar, cols)

    def draw_body(self, d: "Doc", cols: int, rows: int) -> list:
        gw, tw = self.geometry(d)
        lines = d.lines(tw)
        h = rows - 2
        d.top = max(0, min(d.top, max(0, len(lines) - h)))
        # Scrolling (the wheel, say) takes the highlight along, so it stays on screen.
        d.cursor = max(d.top, min(d.cursor, d.top + h - 1, len(lines) - 1))
        out = []
        numw = gw - 4
        q = self.query.lower()
        # scrollbar thumb
        total = len(lines)
        if total > h:
            size = max(1, h * h // total)
            pos = (h - size) * d.top // max(1, total - h)
        else:
            size = pos = None
        for r in range(h):
            idx = d.top + r
            line = lines[idx] if idx < total else None
            here = self.focused and line is not None and idx == d.cursor
            if here:  # on a diff's tinted line too, so the highlight never disappears
                bg = mix(line.bg, C["accent"], 0.24) if line.bg else C["caret_row"]
            else:
                bg = line.bg if line and line.bg else C["bg"]
            segs = []
            if gw > 2:
                num = str(line.num) if line and line.num is not None else ""
                segs.append((" " + num.rjust(numw) + " ", St(fg=C["bar_fg"] if here else C["gutter"])))
                mark = line.mark if line else None
                if mark == "add":
                    segs.append(("▎", St(fg=C["mark_add"])))
                elif mark == "mod":
                    segs.append(("▎", St(fg=C["mark_mod"])))
                elif mark == "del":
                    segs.append(("‣", St(fg=C["mark_del"])))
                else:
                    segs.append((" ", PLAIN))
                segs.append((" ", PLAIN))
            else:
                segs.append(("  ", PLAIN))
            if line:
                body, _ = clip(line.segs, 0 if d.wrap else d.left, tw)
                if q:
                    plain = "".join(t for t, _ in body).lower()
                    ranges, k = [], plain.find(q)
                    while k != -1:
                        ranges.append((k, k + len(q)))
                        k = plain.find(q, k + len(q))
                    body = overlay(body, ranges, C["find"])
                body, used = clip(body, 0, tw)
                segs += body + [(" " * (tw - used), PLAIN)]
            else:
                segs.append((" " * tw, PLAIN))
            thumb = size is not None and pos <= r < pos + size
            segs.append(("▐" if thumb else " ", St(fg=C["thumb"], bg=C["bg"])))
            out.append(self.row(r + 1, segs, bg, cols))
        return out

    def draw_blank_body(self, cols: int, rows: int) -> list:
        return [self.row(r + 1, [], C["bg"], cols) for r in range(rows - 2)]

    def draw_editor(self, d: "Doc", cols: int, rows: int) -> list:
        """The edit buffer: caret line, selection, find matches, live marks."""
        ed = d.ed
        gw, tw = self.geometry(d)
        h = rows - 2
        n = len(ed.lines)
        d.top = max(0, min(d.top, max(0, n - h)))
        numw = gw - 4
        sel = ed.selection()
        q = self.query.lower()
        tokens = ed.tokens or []
        if n > h:
            size = max(1, h * h // n)
            pos = (h - size) * d.top // max(1, n - h)
        else:
            size = pos = None
        out = []
        for r in range(h):
            i = d.top + r
            segs = []
            if i < n:
                line = ed.lines[i]
                caret_line = d.editing and i == ed.row and sel is None
                bg = C["caret_row"] if caret_line else C["bg"]
                num_st = St(fg=C["bar_fg"] if d.editing and i == ed.row else C["gutter"])
                segs.append((" " + str(i + 1).rjust(numw) + " ", num_st))
                mark = ed.marks.get(i + 1)
                segs.append({"add": ("▎", St(fg=C["mark_add"])), "mod": ("▎", St(fg=C["mark_mod"])),
                             "del": ("‣", St(fg=C["mark_del"]))}.get(mark, (" ", PLAIN)))
                segs.append((" ", PLAIN))
                # Highlighting lags typing by a moment; changed lines show plain until then.
                if i < len(tokens) and "".join(t for t, _ in tokens[i]) == line:
                    body = expand(tokens[i])
                else:
                    body = expand([(line, PLAIN)]) if line else []
                if q:
                    low, ranges, k = line.lower(), [], line.lower().find(q)
                    while k != -1:
                        ranges.append((doff(line, k), doff(line, k + len(q))))
                        k = low.find(q, k + len(q))
                    body = overlay(body, ranges, C["find"])
                if sel and sel[0][0] <= i <= sel[1][0]:
                    a = sel[0][1] if i == sel[0][0] else 0
                    b = sel[1][1] if i == sel[1][0] else len(line)
                    a, b = doff(line, a), doff(line, b)
                    if i != sel[1][0]:  # the selected line break
                        body = body + [(" ", PLAIN)]
                        b += 1
                    body = overlay(body, [(a, b)], C["sel"])
                body, used = clip(body, d.left, tw)
                segs += body + [(" " * (tw - used), PLAIN)]
                if d.editing and i == ed.row:
                    x = gw + to_col(line, ed.col) - d.left
                    if gw <= x < gw + tw:
                        self.caret = (r + 1, x)
            else:
                bg = C["bg"]
                segs.append((" " * (gw + tw), PLAIN))
            thumb = size is not None and pos <= r < pos + size
            segs.append(("▐" if thumb else " ", St(fg=C["thumb"], bg=C["bg"])))
            out.append(self.row(r + 1, segs, bg, cols))
        return out

    def draw_message(self, cols: int, rows: int, msgs: list) -> list:
        out = self.draw_blank_body(cols, rows)
        y0 = 1 + (rows - 2 - len(msgs)) // 2
        for k, (text, st) in enumerate(msgs):
            x = max(0, (cols - strw(text)) // 2)
            out[y0 - 1 + k] = self.row(y0 + k, [(" " * x, PLAIN), (text, st)], C["bg"], cols)
        return out

    def draw_empty(self, cols: int, rows: int) -> list:
        return self.draw_message(cols, rows, [
            ("No files are open", St(fg=C["fg"])),
            ("Press Enter on a file in the tree", DIM)])

    def place_image(self, d: "Doc", cols: int, rows: int, cell_w: float, cell_h: float) -> "str | None":
        img_id, png, w, h = d.prepare_image()
        out = []
        if not d.gfx_sent:
            try:
                with open(png, "rb") as f:
                    data = base64.b64encode(f.read()).decode()
            except OSError:
                return None
            chunks = [data[i:i + 4096] for i in range(0, len(data), 4096)] or [""]
            for k, chunk in enumerate(chunks):
                more = 1 if k < len(chunks) - 1 else 0
                head = f"a=t,f=100,t=d,i={img_id},q=2,m={more}" if k == 0 else f"m={more}"
                out.append(f"\x1b_G{head};{chunk}\x1b\\")
            d.gfx_sent = True
        area_c, area_r = cols - 4, rows - 4
        scale = min(1.0, area_c * cell_w / w, area_r * cell_h / h)
        c = max(1, round(w * scale / cell_w))
        r = max(1, round(h * scale / cell_h))
        x0 = (cols - c) // 2
        y0 = 1 + (rows - 2 - r) // 2
        out.append("\x1b_Ga=d,d=a,q=2\x1b\\")
        out.append(f"\x1b[{y0 + 1};{x0 + 1}H\x1b_Ga=p,i={img_id},p=1,c={c},r={r},C=1,q=2\x1b\\")
        self.placed = img_id
        return "".join(out)

    def draw_status(self, d: "Doc | None", cols: int, rows: int) -> str:
        bar = C["bar"]
        y = rows - 1
        if self.confirm is not None:
            return self.row(y, [(" " + self.confirm[0], St(fg=C["heading"], bg=bar, bold=True))], bar, cols)
        if self.prompt is not None:
            return self.row(y, [(" Find: ", St(fg=C["bar_fg"], bg=bar, bold=True)),
                                (self.prompt + "▏", St(fg=C["heading"], bg=bar))], bar, cols)
        left = []
        if self.msg:
            left = [(" " + self.msg, St(fg=C["heading"], bg=bar))]
        elif d:
            rel = os.path.relpath(d.path, os.path.dirname(d.cwd.rstrip("/")) or "/")
            parts = rel.split(os.sep)
            left.append((" ", St(bg=bar)))
            for k, p in enumerate(parts):
                if k:
                    left.append((" › ", St(fg=C["dim"], bg=bar)))
                left.append((p, St(fg=C["heading"] if k == len(parts) - 1 else C["bar_fg"], bg=bar)))
        right = ""
        if d:
            info = []
            if d.buffer_shown():
                ed = d.ed
                info.append(f"Ln {ed.row + 1}, Col {to_col(ed.lines[ed.row], ed.col) + 1}")
                chosen = ed.selected_text()
                if chosen:
                    k = chosen.count("\n")
                    info.append(f"{len(chosen)} chars" + (f", {k + 1} lines" if k else ""))
                if ed.conflict:
                    info.append("Changed on disk")
                if ed.dirty:
                    info.append("Modified")
                info.append("CRLF" if ed.crlf else "LF")
                info.append("Tab" if ed.unit == "\t" else f"{len(ed.unit)} spaces")
            elif d.type == "image" and d.gfx and d.gfx[2]:
                info.append(f"{d.gfx[2]}×{d.gfx[3]}")
            elif d.type not in ("image", "binary"):
                _, tw = self.geometry(d)
                total = len(d.lines(tw))
                last = min(total, d.top + rows - 2)
                info.append(f"{min(total, d.top + 1)}–{last} of {total}")
            if d.wrap:
                info.append("Wrap")
            info += [x for x in (d.mode_name(), d.language()) if x]
            right = "   ".join(info) + "  "
        space = cols - segw(left) - strw(right)
        if space < 1:
            right = ""
            space = cols - segw(left)
        return self.row(y, left + [(" " * max(0, space), St(bg=bar)), (right, St(fg=C["bar_fg"], bg=bar))],
                        bar, cols)

    def draw_help(self, cols: int, rows: int) -> list:
        d = self.doc()
        editing = bool(d and d.editing and d.buffer_shown())
        keys = HELP_EDIT if editing else self.keys.help()
        kw = max(len(k) for k, _ in keys) + 2
        w = min(cols - 2, kw + max(len(v) for _, v in keys) + 4)
        h = min(rows - 2, len(keys) + 2)
        x0, y0 = (cols - w) // 2, max(1, (rows - h) // 2)
        bg, b = C["bar"], St(fg=C["border"], bg=C["bar"])
        out = []

        def line(y: int, segs: list):
            segs, used = clip(segs, 0, w)
            body = "".join(sgr(st, bg) + t for t, st in segs) + sgr(PLAIN, bg) + " " * (w - used)
            out.append(f"\x1b[{y + 1};{x0 + 1}H" + body)

        title = "╭─ Editor keys " if editing else "╭─ Viewer keys "
        line(y0, [(title + "─" * max(0, w - 16) + "╮", b)])
        for k, (key, what) in enumerate(keys[:h - 2]):
            line(y0 + 1 + k, [("│ ", b), (key.ljust(kw), St(fg=C["link"], bg=bg)),
                              (what.ljust(w - kw - 4), St(fg=C["fg"], bg=bg)), (" │", b)])
        line(y0 + h - 1, [("╰" + "─" * (w - 2) + "╯", b)])
        return out


def main():
    ap = argparse.ArgumentParser(description="frex tabbed viewer")
    ap.add_argument("--height", type=float, help="share of the split to keep while the app lays it out")
    ap.add_argument("--socket", help="default: derived from REX_BLOCK, where the tree looks")
    ap.add_argument("--restore", help=argparse.SUPPRESS)  # state saved by restart()
    args = ap.parse_args()
    if not args.socket:
        block = os.environ.get("REX_BLOCK")
        if not block:
            ap.error("--socket is required outside Rex")
        args.socket = viewer_socket(block)
    # Closing the pane or tab sends SIGHUP: exit normally so the socket is removed.
    for sig in (signal.SIGHUP, signal.SIGTERM):
        signal.signal(sig, lambda *_: sys.exit(0))
    try:
        app = App(args.socket, args.height)
        if args.restore:
            app.restore(args.restore)
        app.run()
    except KeyboardInterrupt:
        pass
    finally:
        try:
            os.unlink(args.socket)
        except OSError:
            pass


if __name__ == "__main__":
    main()
