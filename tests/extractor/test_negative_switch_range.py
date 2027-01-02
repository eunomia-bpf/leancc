"""Negative soundness tests for `switch` literal ranges the other negative
suites do not pin: a case or selector literal outside the signed or
unsigned range of its selector width must drop the whole terminator to
`extram` instead of wrapping onto a case the selector can never name,
while both spellings of every in-range value (the high bit as a negative
decimal, or as its unsigned word) stay a real `Term.switch`. Each
rejection is paired with the untampered in-range emission it was derived
from."""

from io import StringIO
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
for part in ("usecases/linux/scripts", "solver/flow", "extractor/llvm"):
    sys.path.insert(0, str(ROOT / part))
import extract as K


def parse(body, decl="define i32 @f(i8 %x)"):
    return K.parse_ll('target datalayout = "e-p:64:64-i64:64"\n'
                      f"{decl} {{\nentry:\n{body}\n}}\n")[0]


def emit(fn):
    out = StringIO()
    K.emit_lean_fn(out, fn)
    return out.getvalue().partition("\ndef asmSites_")[0]


def switch_op(line):
    return K.parse_one_insn(line)["op"]


class NegativeSwitchCaseRange(unittest.TestCase):
    def test_case_above_unsigned_range_drops(self):
        # `i8 256` wrapped to case 0, so a selector reading 0 would take
        # an edge LLVM never named; the terminator must fail closed.
        fn = parse("  switch i8 %x, label %d [ i8 256, label %one ]\n"
                   "d:\n  ret i32 0\none:\n  ret i32 1")
        self.assertEqual(fn["blocks"][0][1][0]["op"], "extram")
        out = emit(fn)
        self.assertIn('Instr.extram "other" 0 Val.undef Val.undef', out)
        self.assertIn("Term.unreachable", out)
        self.assertNotIn("Term.switch", out)

    def test_case_below_signed_range_drops(self):
        # `i8 -129` wrapped to case 127, colliding with the real case 127.
        self.assertEqual(switch_op("switch i8 %x, label %d [i8 -129, label %one]"),
                         "extram")
        # One past the 64-bit signed floor wraps the same way.
        self.assertEqual(
            switch_op("switch i64 %x, label %d [i64 -9223372036854775809, label %one]"),
            "extram")

    def test_in_range_high_bit_spellings_stay_switches(self):
        # Both spellings of the high bit name the same word and must emit.
        for line, value in (
                ("switch i8 %x, label %d [i8 255, label %one]", 255),
                ("switch i8 %x, label %d [i8 -1, label %one]", 255),
                ("switch i8 %x, label %d [i8 128, label %one]", 128),
                ("switch i8 %x, label %d [i8 -128, label %one]", 128),
                ("switch i64 %x, label %d [i64 18446744073709551615, label %one]",
                 18446744073709551615),
                ("switch i64 %x, label %d [i64 -9223372036854775808, label %one]",
                 9223372036854775808)):
            ins = K.parse_one_insn(line)
            self.assertEqual(ins["op"], "switch", line)
            self.assertEqual(ins["cases"], [(value, "%one")], line)

    def test_i1_only_zero_and_one(self):
        # An `i1` literal is one bit: 2 wraps to 0 and -1 wraps to 1,
        # either of which would invent a case.
        for line in ("switch i1 %x, label %d [i1 2, label %one]",
                     "switch i1 %x, label %d [i1 -1, label %one]"):
            self.assertEqual(switch_op(line), "extram", line)
        for line, value in (("switch i1 %x, label %d [i1 1, label %one]", 1),
                            ("switch i1 %x, label %d [i1 0, label %one]", 0)):
            self.assertEqual(K.parse_one_insn(line)["cases"], [(value, "%one")], line)


class NegativeSwitchSelectorRange(unittest.TestCase):
    def test_selector_literal_out_of_range_drops(self):
        # A constant selector that wraps changes which case the
        # terminator takes before any register is read.
        for line in ("switch i8 256, label %d [i8 0, label %one]",
                     "switch i8 -129, label %d [i8 127, label %one]",
                     "switch i1 2, label %d [i1 0, label %one]"):
            self.assertEqual(switch_op(line), "extram", line)

    def test_selector_literal_in_range_normalizes(self):
        # In-range constant selectors normalize to their word, as before.
        for line, value in (("switch i8 -1, label %d [i8 255, label %one]", "255"),
                            ("switch i8 255, label %d [i8 255, label %one]", "255"),
                            ("switch i8 -128, label %d [i8 128, label %one]", "128")):
            ins = K.parse_one_insn(line)
            self.assertEqual(ins["op"], "switch", line)
            self.assertEqual(ins["v"], value, line)

    def test_wrapped_case_does_not_collide_with_real_case(self):
        # The rejection is what keeps a wrapped `256` from silently
        # stealing the real `0` case in one table.
        fn = parse("  switch i8 %x, label %d [ i8 256, label %one i8 0, label %two ]\n"
                   "d:\n  ret i32 0\none:\n  ret i32 1\ntwo:\n  ret i32 2")
        self.assertEqual(fn["blocks"][0][1][0]["op"], "extram")
        self.assertNotIn("Term.switch", emit(fn))


if __name__ == "__main__":
    unittest.main()
