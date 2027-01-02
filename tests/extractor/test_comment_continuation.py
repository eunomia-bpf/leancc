"""Trailing `;` comments must not join or split instructions.

A bracket or quote inside a comment used to make the continuation
decision, so `add ... ; (` consumed the following `store` line and the
store vanished from the extracted function. Both label layouts are
covered, against a comment-free control.
"""

from pathlib import Path
import shutil
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
for part in ("usecases/linux/scripts", "solver/flow", "extractor/llvm"):
    sys.path.insert(0, str(ROOT / part))
import ssa
import extract as K

HEADER = 'target datalayout = "e-p:64:64-i64:64"\n'

COMMENTED = HEADER + """define i32 @f(ptr %p) {
start:
  %x = add i32 0, 0 ; (
  store i32 1, ptr %p ; )
  ret i32 7
}
"""

CONTROL = HEADER + """define i32 @f(ptr %p) {
start:
  %x = add i32 0, 0
  store i32 1, ptr %p
  ret i32 7
}
"""

SAME_LINE = HEADER + """define i32 @f(ptr %p) {
start: %x = add i32 0, 0 ; (
  store i32 1, ptr %p ; )
  ret i32 7
}
"""

QUOTED = HEADER + """define i32 @g(i32 %a, i32 %b) {
entry:
  %r = call i32 asm "add $0, $1 ; kept", "=r,r,r"(i32 %a, i32 %b)
  ret i32 %r
}
"""

MULTILINE = HEADER + """define i64 @h(i64 %a) {
entry:
  %v = call i64 @f(i64 %a,
    i64 2)
  ret i64 %v
}

declare i64 @f(i64, i64)
"""

UNTERMINATED_QUOTE_COMMENT = HEADER + """define i32 @u(i32 %a) {
entry:
  %x = add i32 %a, 0 ; "unclosed quote
  ret i32 %x
}
"""


def parse(text):
    fn, = K.parse_ll(text)
    return fn


def ops(fn):
    return [ins["op"] for _, block in fn["blocks"] for ins in block]


class CommentContinuationTest(unittest.TestCase):
    def test_comments_do_not_consume_the_store(self):
        for text in (COMMENTED, SAME_LINE):
            fn = parse(text)
            self.assertEqual(ops(fn), ["add", "store", "ret"])
            self.assertEqual(ops(fn), ops(parse(CONTROL)))
            # A dropped store would wrongly admit the read-only plan.
            self.assertNotIn("read_only", ssa.plans(fn))

    def test_quoted_semicolon_survives(self):
        fn = parse(QUOTED)
        self.assertEqual(ops(fn), ["call_asm", "ret"])
        self.assertEqual(fn["blocks"][0][1][0]["text"], "add $0, $1 ; kept")
        self.assertEqual(fn["blocks"][0][1][0]["args"], ["%a", "%b"])

    def test_genuine_multiline_instruction_still_joins(self):
        fn = parse(MULTILINE)
        self.assertEqual(ops(fn), ["call", "ret"])
        self.assertEqual(fn["blocks"][0][1][0]["args"], ["%a", "2"])

    def test_unterminated_quote_in_comment_does_not_swallow(self):
        self.assertEqual(ops(parse(UNTERMINATED_QUOTE_COMMENT)), ["add", "ret"])

    @unittest.skipUnless(shutil.which("llvm-as"), "llvm-as not installed")
    def test_fixtures_are_valid_llvm(self):
        for text in (COMMENTED, CONTROL, SAME_LINE, QUOTED, MULTILINE):
            run = subprocess.run(["llvm-as", "-o", "/dev/null"], input=text,
                                 capture_output=True, text=True)
            self.assertEqual(run.returncode, 0, run.stderr)


if __name__ == "__main__":
    unittest.main()
