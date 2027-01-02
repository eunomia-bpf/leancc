"""Negative soundness tests for terminator shapes the other negative
suites do not pin: a bare or valueless `ret`, a `ret void` carrying a
value, a result name on `ret`/`br`/`unreachable`, and trailing junk on
`unreachable` must degrade to `extram` / `Term.unreachable` instead of
emitting an honest `Term.ret` (word 0) or `Term.unreachable`. A
valueless `ret i32` used to read back as word 0 and `ret void 1` as
`Term.ret (some 1)`, so a tampered terminator checked as a defined
return. Each rejection is paired with the untampered terminator."""

from io import StringIO
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "extractor" / "llvm"))
import extract as K


def parse(body, decl="define i32 @f(i32 %x, i1 %c)"):
    return K.parse_ll('target datalayout = "e-p:64:64-i64:64"\n'
                      f"{decl} {{\nentry:\n{body}\n}}\n")[0]


def parse_void(body):
    return K.parse_ll('target datalayout = "e-p:64:64-i64:64"\n'
                      f"define void @f(i32 %x) {{\nentry:\n{body}\n}}\n")[0]


def emit(fn):
    out = StringIO()
    K.emit_lean_fn(out, fn)
    return out.getvalue().partition("\ndef asmSites_")[0]


def first_op(fn):
    return fn["blocks"][0][1][0]["op"]


class NegativeRetShape(unittest.TestCase):
    def test_bare_ret_is_extram(self):
        fn = parse("  ret")
        self.assertEqual(first_op(fn), "extram")
        out = emit(fn)
        self.assertIn('Instr.extram "other" 0 Val.undef Val.undef', out)
        self.assertIn("Term.unreachable", out)

    def test_typeless_ret_is_extram(self):
        fn = parse("  ret i32")
        self.assertEqual(first_op(fn), "extram")
        self.assertNotIn("Term.ret", emit(fn))

    def test_ret_void_with_value_is_extram(self):
        fn = parse_void("  ret void 1")
        self.assertEqual(first_op(fn), "extram")
        self.assertNotIn("Term.ret", emit(fn))

    def test_ret_with_result_name_is_extram(self):
        fn = parse("  %r = ret i32 %x")
        self.assertEqual(first_op(fn), "extram")
        self.assertNotIn("Term.ret", emit(fn))

    def test_ret_void_stays_void(self):
        fn = parse_void("  ret void")
        self.assertEqual(first_op(fn), "ret")
        self.assertIn("Term.ret none", emit(fn))

    def test_typed_ret_stays_a_return(self):
        for body in ("  ret i32 %x", "  ret i32 0", "  ret i32 poison"):
            with self.subTest(body=body):
                fn = parse(body)
                self.assertEqual(first_op(fn), "ret")
                self.assertIn("Term.ret (some", emit(fn))


class NegativeUnreachableShape(unittest.TestCase):
    def test_trailing_junk_is_extram(self):
        for body in ("  unreachable junk", "  unreachable 1"):
            with self.subTest(body=body):
                fn = parse(body)
                self.assertEqual(first_op(fn), "extram")
                self.assertIn('Instr.extram "other" 0 Val.undef Val.undef', emit(fn))

    def test_result_named_unreachable_is_extram(self):
        fn = parse("  %r = unreachable")
        self.assertEqual(first_op(fn), "extram")

    def test_bare_unreachable_stays_unreachable(self):
        fn = parse("  unreachable")
        self.assertEqual(first_op(fn), "unreachable")
        self.assertIn("Term.unreachable", emit(fn))


class NegativeBranchResultName(unittest.TestCase):
    def test_result_named_br_is_extram(self):
        fn = parse("  %r = br label %done\ndone:\n  ret i32 0")
        self.assertEqual(first_op(fn), "extram")
        self.assertNotIn("Term.br", emit(fn))

    def test_plain_br_stays_a_branch(self):
        fn = parse("  br label %done\ndone:\n  ret i32 0")
        self.assertEqual(first_op(fn), "br")
        self.assertIn('Term.br "done"', emit(fn))

    def test_plain_cbr_stays_conditional(self):
        fn = parse("  br i1 %c, label %yes, label %no\nyes:\n  ret i32 1\nno:\n  ret i32 0")
        self.assertEqual(first_op(fn), "cbr")
        self.assertIn('Term.cbr', emit(fn))


if __name__ == "__main__":
    unittest.main()
