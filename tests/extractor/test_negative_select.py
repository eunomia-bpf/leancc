"""Negative soundness tests for `select` emission the other negative
suites do not pin: a `select` that does not carry exactly a condition
and two arms must degrade to `extram` (never crash the parser, never
drop the surplus arm), and a poison/undef condition or arm keeps its
kind so the Lean `select` defers or takes the zero witness. Each
rejection is paired with the well-formed three-operand `select`."""

from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "extractor" / "llvm"))
import extract as K


def emit(line):
    return K.emit_insn(K.parse_one_insn(line))


class NegativeSelectArity(unittest.TestCase):
    def test_short_select_is_extram_not_a_crash(self):
        # Two operands: the third arm is absent. The parser must refuse
        # the instruction rather than index past the operand list.
        out = emit("%v = select i1 %c, i32 1")
        self.assertIn('Instr.extram', out)
        self.assertNotIn("Instr.select", out)

    def test_extra_operand_select_is_extram_not_truncated(self):
        # Four operands: a surplus arm must refuse the instruction
        # rather than silently drop it and keep the first two arms.
        out = emit("%v = select i1 %c, i32 1, i32 2, i32 3")
        self.assertIn('Instr.extram', out)
        self.assertNotIn("Instr.select", out)

    def test_wrong_condition_width_is_extram(self):
        # Only an `i1` (or vector `i1`) condition is a `select`; an `i32`
        # condition is not one the scalar model can read as a bit.
        out = emit("%v = select i32 %c, i32 1, i32 2")
        self.assertIn('Instr.extram', out)
        self.assertNotIn("Instr.select", out)

    def test_well_formed_select_keeps_all_operands(self):
        self.assertIn('Instr.select (Val.reg "c") (Ty.i 32) (Val.reg "a") (Val.reg "b")',
                      emit("%v = select i1 %c, i32 %a, i32 %b"))


class NegativeSelectKinds(unittest.TestCase):
    def test_poison_and_undef_condition_keep_kind(self):
        # A poison condition must reach Lean as `Val.poison` so the
        # semantics defers after reading both arms; an `undef` condition
        # reaches it as `Val.undef` and takes the zero witness.
        self.assertIn('Instr.select Val.poison (Ty.i 32) (Val.int 64 (1)) (Val.int 64 (2))',
                      emit("%v = select i1 poison, i32 1, i32 2"))
        self.assertIn('Instr.select Val.undef (Ty.i 32) (Val.int 64 (1)) (Val.int 64 (2))',
                      emit("%v = select i1 undef, i32 1, i32 2"))

    def test_poison_arm_keeps_kind(self):
        # A poison arm stays `Val.poison` (not a word), so the Lean
        # `select` defers when that arm is the chosen one.
        self.assertIn('Instr.select (Val.reg "c") (Ty.i 32) Val.poison (Val.int 64 (2))',
                      emit("%v = select i1 %c, i32 poison, i32 2"))


if __name__ == "__main__":
    unittest.main()
