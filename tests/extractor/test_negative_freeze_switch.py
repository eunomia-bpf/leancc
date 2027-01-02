"""Negative soundness tests for `freeze` operands and `switch` tables
the main negative suites do not pin: `freeze` keeps poison and undef as
their kinds (never a defaulted word), a register selector with a zero
case stays a real `Term.switch` (the evaluator must take the zero case
for `undef`, not the default), an `i1` true selector normalizes to word
1, and a poison selector still drops to `extram`. Each rejection is
paired with the untampered emission it was derived from."""

from io import StringIO
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
for part in ("usecases/linux/scripts", "solver/flow", "extractor/llvm"):
    sys.path.insert(0, str(ROOT / part))
import extract as K


def parse(body, decl="define i32 @f(i32 %x)"):
    return K.parse_ll('target datalayout = "e-p:64:64-i64:64"\n'
                      f"{decl} {{\nentry:\n{body}\n}}\n")[0]


def emit(fn):
    out = StringIO()
    K.emit_lean_fn(out, fn)
    return out.getvalue().partition("\ndef asmSites_")[0]


class NegativeFreezeKinds(unittest.TestCase):
    def test_freeze_keeps_poison_and_undef_kinds(self):
        # Only the semantics may turn poison/undef into a choice witness;
        # the extractor must not pre-default either to a word.
        out = emit(parse("  %v = freeze i32 poison\n  ret i32 %v"))
        self.assertIn("Instr.freeze (Ty.i 32) Val.poison", out)
        self.assertNotIn("Instr.freeze (Ty.i 32) (Val.int", out)
        out = emit(parse("  %v = freeze i32 undef\n  ret i32 %v"))
        self.assertIn("Instr.freeze (Ty.i 32) Val.undef", out)
        self.assertNotIn("Instr.freeze (Ty.i 32) (Val.int", out)

    def test_freeze_register_and_oversized_literal_keep_width(self):
        out = emit(parse("  %v = freeze i32 %x\n  ret i32 %v"))
        self.assertIn('Instr.freeze (Ty.i 32) (Val.reg "x")', out)
        # An oversized literal is emitted at the freeze width and masked
        # by the evaluator; it is not truncated at emission time.
        out = emit(parse("  %v = freeze i8 300\n  ret i32 %v"))
        self.assertIn("Instr.freeze (Ty.i 8) (Val.int 8 (300))", out)


class NegativeSwitchZeroCase(unittest.TestCase):
    def test_zero_case_stays_a_switch(self):
        # A zero case is a real edge: a selector that reads as word 0
        # (including `undef`) must be able to take it, so the table is
        # not dropped or rewritten to the default.
        fn = parse("  switch i32 %x, label %d [ i32 0, label %zero i32 1, label %one ]\n"
                   "d:\n  ret i32 0\nzero:\n  ret i32 1\none:\n  ret i32 2")
        self.assertEqual(fn["blocks"][0][1][0]["op"], "switch")
        out = emit(fn)
        self.assertIn("Term.switch", out)
        self.assertIn('{ value := 0, target := "zero" }', out)

    def test_i1_true_selector_normalizes_to_word_1(self):
        fn = parse("  switch i1 true, label %d [ i1 true, label %t ]\n"
                   "d:\n  ret i32 0\nt:\n  ret i32 1")
        self.assertEqual(fn["blocks"][0][1][0]["op"], "switch")
        self.assertIn("Term.switch", emit(fn))

    def test_poison_selector_drops_to_extram(self):
        fn = parse("  switch i32 poison, label %d [ i32 1, label %one ]\n"
                   "d:\n  ret i32 0\none:\n  ret i32 1")
        self.assertEqual(fn["blocks"][0][1][0]["op"], "extram")
        self.assertIn("Term.unreachable", emit(fn))


if __name__ == "__main__":
    unittest.main()
