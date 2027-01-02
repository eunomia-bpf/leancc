"""Negative soundness tests for `switch` tables the other negative suites
do not pin: a selector wider than 64 bits, a case typed differently from
the selector, or a `true`/`false` case on a non-`i1` selector must all
drop the terminator to `extram` instead of emitting a `Term.switch`
whose 64-bit dispatch would silently read a different word. The
negative decimal of the high bit stays a real case, normalized to its
modulo-2^bits word, and is paired with the untampered form."""

from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "extractor" / "llvm"))
import extract as K


def parse(body, decl="define i32 @f(i32 %x)"):
    return K.parse_ll('target datalayout = "e-p:64:64-i64:64"\n'
                      f"{decl} {{\nentry:\n{body}\n}}\n")[0]


def emit(fn):
    from io import StringIO
    out = StringIO()
    K.emit_lean_fn(out, fn)
    return out.getvalue()


def term_op(fn):
    return fn["blocks"][0][1][0].get("op")


class NegativeSwitchWidths(unittest.TestCase):
    def test_selector_wider_than_64_bits_drops(self):
        # `Term.switch` compares 64-bit words, so an `i128` selector has
        # no dispatch: the terminator is `extram`, never a `Term.switch`.
        fn = parse("  switch i128 %x, label %d [ i128 1, label %one ]\n"
                   "d:\n  ret i32 0\none:\n  ret i32 1")
        self.assertEqual(term_op(fn), "extram")
        self.assertNotIn("Term.switch", emit(fn))

    def test_case_type_mismatch_drops(self):
        # A case typed `i64` under an `i32` selector is not a case of
        # this switch: the whole table is refused, not just the case.
        fn = parse("  switch i32 %x, label %d [ i64 1, label %one ]\n"
                   "d:\n  ret i32 0\none:\n  ret i32 1")
        self.assertEqual(term_op(fn), "extram")
        self.assertNotIn("Term.switch", emit(fn))

    def test_boolean_case_on_wide_selector_drops(self):
        # `true`/`false` cases are only meaningful at `i1`: on an `i32`
        # selector they would read as a word the selector never has.
        fn = parse("  switch i32 %x, label %d [ i32 true, label %one ]\n"
                   "d:\n  ret i32 0\none:\n  ret i32 1")
        self.assertEqual(term_op(fn), "extram")
        self.assertNotIn("Term.switch", emit(fn))

    def test_negative_high_bit_case_is_normalized(self):
        # LLVM prints the high bit as `-1`; the case stays a real
        # `Term.switch` entry normalized to `2^32 - 1`, not zero.
        fn = parse("  switch i32 %x, label %d [ i32 -1, label %one ]\n"
                   "d:\n  ret i32 0\none:\n  ret i32 1")
        self.assertEqual(term_op(fn), "switch")
        self.assertEqual(fn["blocks"][0][1][0]["cases"], [(4294967295, "%one")])
        self.assertIn("Term.switch", emit(fn))

    def test_untampered_switch_stays_a_switch(self):
        fn = parse("  switch i32 %x, label %d [ i32 1, label %one ]\n"
                   "d:\n  ret i32 0\none:\n  ret i32 1")
        self.assertEqual(term_op(fn), "switch")
        self.assertEqual(fn["blocks"][0][1][0]["cases"], [(1, "%one")])
        self.assertIn("Term.switch", emit(fn))


if __name__ == "__main__":
    unittest.main()
