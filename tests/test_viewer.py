"""Headless tests for the viewer: key parsing, the edit buffer, mouse editing.

Run from the checkout:  python3 -m unittest discover -s tests
"""
import importlib.util
import os
import shutil
import subprocess
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("viewer", os.path.join(HERE, "..", "frex", "viewer.py"))
v = importlib.util.module_from_spec(spec)
spec.loader.exec_module(v)
v.set_theme()

try:
    from pygments.lexers import get_lexer_by_name
except ImportError:
    get_lexer_by_name = None


def keys(s):
    return v.parse_keys(s)[0]


class ParseKeys(unittest.TestCase):
    def test_kitty_keys(self):
        self.assertEqual(keys("\x1b[27u"), ["esc"])
        self.assertEqual(keys("\x1b[115;9u"), ["cmd+s"])
        self.assertEqual(keys("\x1b[122;10u"), ["shift+cmd+z"])
        self.assertEqual(keys("\x1b[127;3u"), ["alt+backspace"])
        self.assertEqual(keys("\x1b[9;2u"), ["shift+tab"])
        self.assertEqual(keys("\x1b[47;5u"), ["ctrl+/"])
        self.assertEqual(keys("\x1b[122;2u"), ["Z"])
        self.assertEqual(keys("\x1b[32;5u \x1b[32;2u"), ["ctrl+space", " ", " "])

    def test_legacy_keys(self):
        self.assertEqual(keys("\x03\x13\x7f\r\t"), ["ctrl+c", "ctrl+s", "backspace", "enter", "tab"])
        self.assertEqual(keys("\x1b[1;2D\x1b[1;3C\x1b[1;4A"), ["shift+left", "alt+right", "alt+shift+up"])
        self.assertEqual(keys("\x1b[5;5~\x1b[13~\x1b[Z"), ["ctrl+pgup", "f3", "shift+tab"])
        self.assertEqual(keys("\x1bb\x1b\x7f"), ["alt+b", "alt+backspace"])

    def test_paste_and_partial_sequences(self):
        self.assertEqual(keys("\x1b[200~a\r\nb\x1b[201~x"), [("paste", "a\nb"), "x"])
        self.assertEqual(v.parse_keys("\x1b[200~abc"), ([], "\x1b[200~abc"))
        self.assertEqual(v.parse_keys("\x1b[1;"), ([], "\x1b[1;"))

    def test_focus_events(self):
        self.assertEqual(keys("\x1b[Ij\x1b[O"), [("focus", True), "j", ("focus", False)])

    def test_terminal_replies_are_not_keys(self):
        self.assertEqual(keys("\x1b[?1u\x1b[?62;22c"), [])
        self.assertEqual(keys("\x1b[?997;2n"), [("scheme", True)])
        self.assertEqual(keys("\x1b]11;rgb:ffff/ffff/ffff\x1b\\"), [("osc", 11, "rgb:ffff/ffff/ffff")])


@unittest.skipIf(get_lexer_by_name is None, "needs Pygments")
class Lexers(unittest.TestCase):
    def test_bazel_files_are_starlark(self):
        for name in ("BUILD", "BUILD.bazel", "MODULE.bazel", "WORKSPACE.bazel", "defs.bzl", "x.star"):
            self.assertEqual(v.lexer_for(path="/r/" + name).name, "Python", name)
        self.assertEqual(v.comment_prefix(v.lexer_for(path="/r/MODULE.bazel")), "# ")

    def test_unknown_stays_plain(self):
        self.assertIsNone(v.lexer_for(path="/r/notes.unknownext"))

    def test_swift_types_and_attributes(self):
        from pygments.token import Token
        src = "@MainActor\nfinal class Model {\n  @Published var url: URL? = nil\n  let a = b @ c\n}\n"
        for lexer in (v.lexer_for(path="/r/App.swift"), v.lexer_for(lang="swift")):
            self.assertEqual(lexer.name, "Swift")
            self.assertEqual(v.comment_prefix(lexer), "// ")
            toks = list(v.lex(src, lexer))
            self.assertEqual("".join(t for _, t in toks), src)  # nothing lost or reordered
            kinds = {t: k for k, t in toks if t.strip()}
            self.assertIs(kinds["MainActor"], Token.Name.Decorator)
            self.assertIs(kinds["Published"], Token.Name.Decorator)
            self.assertIs(kinds["URL"], Token.Name.Class)
            self.assertIs(kinds["Model"], Token.Name.Class)
            self.assertIs(kinds["url"], Token.Name.Variable)
            self.assertEqual(toks.count((Token.Name.Decorator, "@")), 2)
        self.assertTrue(v.token_style(Token.Name.Class).fg)
        self.assertTrue(v.token_style(Token.Name.Variable).fg)


class Columns(unittest.TestCase):
    def test_tabs_and_wide_characters(self):
        self.assertEqual(v.to_col("a\tb", 2), 4)
        self.assertEqual(v.from_col("a\tb", 3), 1)
        self.assertEqual(v.from_col("a\tb", 4), 2)
        self.assertEqual(v.doff("a\tb", 2), 4)
        self.assertEqual(v.to_col("héllo 世界", 7), 8)


class EditBuffer(unittest.TestCase):
    def test_line_endings_kept(self):
        b = v.Buffer("a\tb\r\nc\r\n")
        self.assertTrue(b.crlf)
        self.assertEqual(b.lines, ["a\tb", "c"])
        self.assertFalse(v.Buffer("x").final_nl)

    def test_brackets_indent(self):
        b = v.Buffer("foo(bar)")
        b.move_to(0, 4)
        b.newline()
        self.assertEqual(b.lines, ["foo(", "    bar)"])
        b = v.Buffer("x = {}")
        b.move_to(0, 5)
        b.newline()
        self.assertEqual(b.lines, ["x = {", "    ", "}"])
        self.assertEqual((b.row, b.col), (1, 4))

    @unittest.skipIf(get_lexer_by_name is None, "needs Pygments")
    def test_python_typing_undo(self):
        b = v.Buffer("def f():\n    return 1\n", get_lexer_by_name("python"))
        self.assertTrue(b.colon)
        b.move_to(0, 8)
        b.newline()
        self.assertEqual((b.lines[1], b.row, b.col), ("    ", 1, 4))
        b.type("x")
        b.type(" ")
        b.type("y")
        self.assertEqual(b.lines[1], "    x y")
        b.undo_()  # a run of typing undoes as one
        self.assertEqual(b.lines, ["def f():", "    ", "    return 1"])
        b.undo_()
        self.assertEqual(b.lines, ["def f():", "    return 1"])
        self.assertFalse(b.dirty)
        b.redo_()
        b.redo_()
        self.assertTrue(b.dirty)
        b.move_to(1, 4)
        b.backspace()  # in the indent: back one level
        self.assertEqual(b.lines[1], "x y")

    def test_words_and_selection(self):
        b = v.Buffer("one two_three  four")
        b.horizontal(1, word=True)
        self.assertEqual(b.col, 3)
        b.horizontal(1, word=True)
        self.assertEqual(b.col, 13)
        b.horizontal(-1, word=True)
        self.assertEqual(b.col, 4)
        b.select_word(0, 6)
        self.assertEqual(b.selected_text(), "two_three")

    def test_indent_move_comment_duplicate(self):
        b = v.Buffer("a\nb\nc")
        b.move_to(1, 1, select=True)
        b.indent()
        self.assertEqual(b.lines, ["    a", "    b", "c"])
        b.indent(out=True)
        self.assertEqual(b.lines, ["a", "b", "c"])
        b.move_to(2, 0)
        b.move_lines(-1)
        self.assertEqual((b.lines, b.row), (["a", "c", "b"], 1))
        b.toggle_comment("# ")
        self.assertEqual((b.lines[1], b.row), ("# c", 2))
        b.move_to(1, 0)
        b.toggle_comment("# ")
        self.assertEqual(b.lines[1], "c")
        b = v.Buffer("abc\ndef")
        b.move_to(0, 1)
        b.move_to(1, 2, select=True)
        b.duplicate()
        self.assertEqual(b.lines, ["abc", "debc", "def"])


@unittest.skipIf(shutil.which("git") is None, "needs git")
class Editing(unittest.TestCase):
    """The App, without a terminal: clicks, prompts, saving."""

    def restore_editor(self):
        for k, val in self.env.items():
            if val is not None:
                os.environ[k] = val

    def setUp(self):
        # These test the built-in editor: not opted in to $EDITOR.
        self.env = {k: os.environ.pop(k, None) for k in ("VISUAL", "EDITOR", "FREX_EXTERNAL_EDITOR")}
        self.addCleanup(self.restore_editor)
        self.dir = tempfile.mkdtemp(prefix="frex-test-")
        self.path = os.path.join(self.dir, "app.py")
        with open(self.path, "w") as f:
            f.write('def greet(name):\n    return "hi " + name\n')
        git = ["git", "-c", "user.email=t@t", "-c", "user.name=t"]
        subprocess.run(["git", "init", "-q"], cwd=self.dir, check=True)
        subprocess.run(git + ["add", "."], cwd=self.dir, check=True)
        subprocess.run(git + ["commit", "-qm", "init"], cwd=self.dir, check=True)
        self.app = v.App(os.path.join(self.dir, "viewer.sock"))
        self.app.size = lambda: (80, 24, 8, 16)
        self.app.rex = lambda *a: True
        self.app.write = lambda s: None
        self.app.docs.append(v.Doc({"path": self.path, "cwd": self.dir, "mode": "view"}))
        self.doc = self.app.docs[0]
        self.gw = self.app.geometry(self.doc)[0]

    def tearDown(self):
        shutil.rmtree(self.dir, ignore_errors=True)

    def click(self, x, y, b=0, double=False):
        for _ in range(2 if double else 1):
            self.app.handle(("mouse", b, self.gw + x, y, True))
            self.app.handle(("mouse", b, self.gw + x, y, False))

    def test_click_drag_and_words(self):
        self.click(4, 2)
        ed = self.doc.ed
        self.assertTrue(self.doc.editing)
        self.assertEqual((ed.row, ed.col), (1, 4))
        self.app.handle(("mouse", 0, self.gw, 1, True))
        self.app.handle(("mouse", 32, self.gw + 10, 2, True))
        self.app.handle(("mouse", 0, self.gw + 10, 2, False))
        self.assertEqual(ed.selected_text(), "def greet(name):\n    return")
        self.click(6, 2, double=True)
        self.assertEqual(ed.selected_text(), "return")

    def test_save_and_prompts(self):
        self.click(0, 1)
        self.app.handle("X")
        self.assertTrue(self.doc.ed.dirty)
        self.app.handle("esc")
        self.assertFalse(self.doc.editing)
        self.app.handle("x")  # close: asks first
        self.assertIn("Save changes", self.app.confirm[0])
        self.app.handle("esc")
        self.assertIsNone(self.app.handle("Q"))  # quit: asks first
        self.app.handle("n")
        self.assertFalse(self.app.quitting)
        self.app.handle("ctrl+s")
        with open(self.path) as f:
            self.assertEqual(f.readline(), "Xdef greet(name):\n")
        self.assertIsNone(self.doc.ed)  # saved from the view: back to the file

    def test_cursor_line_moves_and_edits_there(self):
        self.app.handle(("focus", True))
        self.assertTrue(self.app.focused)
        self.app.handle("j")
        self.assertEqual(self.doc.cursor, 1)
        self.app.handle("e")  # edit where the highlight is
        self.assertEqual(self.doc.ed.row, 1)
        self.doc.ed.move_to(0, 0)
        self.app.handle("esc")  # and the highlight carries on from the caret
        self.assertEqual(self.doc.cursor, 0)

    def test_tab_switch_tells_the_tree(self):
        sent = []
        v.tell = lambda path, msg: sent.append((path, msg))
        try:
            other = os.path.join(self.dir, "other.py")
            open(other, "w").close()
            self.app.inbox.put({"op": "open", "path": other, "cwd": self.dir, "tree": "block:t"})
            self.app.receive()
            self.app.reveal_in_tree()
            self.assertEqual(sent, [])  # the tree opened it: it knows
            self.app.handle("[")
            self.app.reveal_in_tree()
            self.assertEqual(sent, [(v.tree_socket("block:t"), {"op": "reveal", "path": self.path})])
        finally:
            del v.tell

    def test_disk_change_while_editing(self):
        self.click(0, 1)
        self.app.handle("X")
        with open(self.path, "a") as f:
            f.write("# changed elsewhere\n")
        os.utime(self.path, ns=(1, 1))
        self.doc.checked = 0
        self.assertTrue(self.doc.changed_on_disk())
        self.assertTrue(self.doc.ed.conflict)
        self.app.handle("ctrl+s")  # asks before overwriting
        self.assertIn("changed on disk", self.app.confirm[0])
        self.app.handle("y")
        with open(self.path) as f:
            self.assertNotIn("changed elsewhere", f.read())


@unittest.skipIf(shutil.which("git") is None, "needs git")
class BranchBase(unittest.TestCase):
    """The tree switches to branch mode: open files compare with the merge-base."""

    def setUp(self):
        self.dir = tempfile.mkdtemp(prefix="frex-test-")
        self.path = os.path.join(self.dir, "app.py")

        def g(*args):
            return subprocess.run(["git", "-c", "user.email=t@t", "-c", "user.name=t", *args], cwd=self.dir,
                                  check=True, capture_output=True, text=True).stdout.strip()

        with open(self.path, "w") as f:
            f.write("a = 1\nb = 2\n")
        g("init", "-q", "-b", "main")
        g("add", ".")
        g("commit", "-qm", "init")
        g("checkout", "-q", "-b", "feature")
        with open(self.path, "w") as f:
            f.write("a = 1\nb = 3\nc = 4\n")
        g("commit", "-qam", "feature")  # committed: nothing against HEAD
        self.mb = g("merge-base", "HEAD", "main")
        self.app = v.App(os.path.join(self.dir, "viewer.sock"))
        self.app.size = lambda: (80, 24, 8, 16)
        self.app.rex = lambda *a: True
        self.app.write = lambda s: None
        self.app.docs.append(v.Doc({"path": self.path, "cwd": self.dir, "mode": "view"}))
        self.doc = self.app.docs[0]

    def tearDown(self):
        shutil.rmtree(self.dir, ignore_errors=True)

    def test_moves_to_merge_base_and_back(self):
        d = self.doc
        self.assertEqual((d.rev, d.gutter_marks(3), d.diff), ("HEAD", {}, None))
        self.app.set_base({"op": "base", "root": self.dir, "rev": self.mb, "rev_name": "main",
                           "files": {self.path: "modified"}})
        self.assertEqual(d.rev_name, "main")
        self.assertEqual(d.gutter_marks(3), {2: "mod", 3: "mod"})
        d.show_diff = True
        d.reload()
        text = "".join(t for line in d.diff_lines() for t, _ in line.segs)
        self.assertIn("c = 4", text)
        self.app.set_base({"op": "base", "root": self.dir, "rev": None, "rev_name": None, "files": {}})
        self.assertEqual((d.rev, d.diff, d.show_diff), ("HEAD", None, False))
        self.assertEqual(d.msg["rev"], None)  # what a restart rebuilds the tab from

    def test_unsaved_edits_survive(self):
        self.app.start_edit(self.doc)
        self.doc.ed.type("X")
        self.app.set_base({"op": "base", "root": self.dir, "rev": self.mb, "rev_name": "main",
                           "files": {self.path: "modified"}})
        self.assertTrue(self.doc.ed.dirty)
        self.assertEqual(self.doc.ed.base, ["a = 1", "b = 2"])


if __name__ == "__main__":
    unittest.main()


class ExternalEditor(unittest.TestCase):
    def setUp(self):
        self.old = {k: os.environ.get(k) for k in ("VISUAL", "EDITOR", "FREX_EXTERNAL_EDITOR")}

    def tearDown(self):
        for k, val in self.old.items():
            if val is None:
                os.environ.pop(k, None)
            else:
                os.environ[k] = val

    def test_visual_then_editor_then_none(self):
        os.environ.pop("VISUAL", None)
        os.environ.pop("EDITOR", None)
        self.assertEqual(v.user_editor(), "")
        os.environ["EDITOR"] = "nvim"
        self.assertEqual(v.user_editor(), "nvim")
        os.environ["VISUAL"] = "hx"
        self.assertEqual(v.user_editor(), "hx")

    def test_only_when_opted_in(self):
        os.environ.pop("VISUAL", None)
        os.environ["EDITOR"] = "nvim"
        os.environ.pop("FREX_EXTERNAL_EDITOR", None)
        self.assertEqual(v.external_editor(), "")      # set, but not opted in
        os.environ["FREX_EXTERNAL_EDITOR"] = "1"
        self.assertEqual(v.external_editor(), "nvim")
        os.environ.pop("EDITOR")
        self.assertEqual(v.external_editor(), "")      # opted in, nothing set

    def test_line_arguments(self):
        self.assertEqual(v.editor_args("vim", "a.py", 42), ["+42", "a.py"])
        self.assertEqual(v.editor_args("/opt/homebrew/bin/nvim -u NONE", "a.py", 42), ["+42", "a.py"])
        self.assertEqual(v.editor_args("hx", "a.py", 42), ["a.py:42"])
        self.assertEqual(v.editor_args("code --wait", "a.py", 42), ["-g", "a.py:42"])
        self.assertEqual(v.editor_args("someeditor", "a.py", 42), ["a.py"])
        self.assertEqual(v.editor_args("vim", "a.py", 1), ["a.py"])
