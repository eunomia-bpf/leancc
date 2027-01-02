"""Negative soundness tests for shifts and divisions at the extractor
boundary: an over-width shift amount, a zero divisor, a signed
minimum by minus one, and poison operands are preserved verbatim for
the Lean checker to reject, never masked, clamped, or defaulted here.
Flags (`nsw`/`nuw`/`exact`/`disjoint`) are recorded as written even
where they are inert for the operation, and operand kinds outside the
integer grammar (hex literals, floats, vectors, missing operands)
degrade instead of inventing a word. Each case is paired with the
untampered emission it was derived from."""

from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "extractor" / "llvm"))
import extract as K


def emit(line):
    return K.emit_insn(K.parse_one_insn(line))


class NegativeShiftAmounts(unittest.TestCase):
    def test_over_width_amount_preserved_for_checker(self):
        # The amount 8 at width 8 is UB, but the extractor must not
        # mask it to 0: the checker rejects on the preserved value.
        out = emit("%p = shl i8 1, 8")
        self.assertIn("Instr.binop (BinOp.shl) { nsw := false, nuw := false, "
                      "exact := false } 8 (Val.int 8 (1)) (Val.int 8 (8))", out)
        out = emit("%p = shl i8 1, 7")
        self.assertIn("(Val.int 8 (1)) (Val.int 8 (7))", out)

    def test_shift_flags_recorded_verbatim(self):
        self.assertIn("{ nsw := true, nuw := false, exact := false } 8",
                      emit("%p = shl nsw i8 64, 1"))
        self.assertIn("{ nsw := false, nuw := true, exact := false } 8",
                      emit("%p = shl nuw i8 128, 1"))
        self.assertIn("{ nsw := false, nuw := false, exact := true } 8",
                      emit("%p = lshr exact i8 3, 1"))
        self.assertIn("{ nsw := false, nuw := false, exact := true } 8",
                      emit("%p = ashr exact i8 249, 1"))
        # A flag meaningless for the operation is still recorded: the
        # checker decides which flags matter, not the parser.
        self.assertIn("exact := false, disjoint := true",
                      emit("%p = shl disjoint i8 1, 1"))

    def test_shift_operands_preserved_verbatim(self):
        self.assertIn("(Val.int 8 (1)) Val.poison", emit("%p = shl i8 1, poison"))
        self.assertIn("(Val.int 8 (1)) Val.undef", emit("%p = shl i8 1, undef"))
        # Over-width and negative literals keep their written value;
        # masking to the width is the checker's job.
        self.assertIn("(Val.int 8 (256)) (Val.int 8 (1))", emit("%p = shl i8 256, 1"))
        self.assertIn("(Val.int 8 (-1)) (Val.int 8 (1))", emit("%p = shl i8 -1, 1"))

    def test_shift_operand_kinds_degrade(self):
        # Hex literals are outside the integer grammar: no invented word.
        self.assertIn('Val.reg "<unsized>"', emit("%p = shl i8 0xff, 1"))
        # A floating-point shift is not an integer operation at all:
        # it degrades to extram instead of reading at a guessed width.
        self.assertIn("Instr.extram", emit("%p = shl float 1.0, 2.0"))
        # A vector shift has no scalar emission.
        self.assertIn('Instr.freeze (Ty.i 1) (Val.reg "<vector>")',
                      emit("%p = shl <2 x i8> <i8 1, i8 2>, <i8 1, i8 1>"))
        # A missing operand degrades to extram, not a default word.
        self.assertIn("Instr.extram", emit("%p = shl i8 1"))


class NegativeDivisionOperands(unittest.TestCase):
    def test_zero_divisor_and_signed_minimum_preserved(self):
        self.assertIn("(Val.int 8 (7)) (Val.int 8 (0))", emit("%p = udiv i8 7, 0"))
        self.assertIn("(Val.int 8 (128)) (Val.int 8 (255))", emit("%p = sdiv i8 128, 255"))

    def test_division_exact_flags_recorded_verbatim(self):
        for op in ("udiv", "sdiv", "urem", "srem"):
            with self.subTest(op=op):
                self.assertIn(f"Instr.binop (BinOp.{op}) {{ nsw := false, nuw := false, "
                              "exact := true } 8", emit(f"%p = {op} exact i8 7, 3"))

    def test_division_poison_operands_preserved(self):
        self.assertIn("Val.poison (Val.int 8 (3))", emit("%p = udiv i8 poison, 3"))
        self.assertIn("(Val.int 8 (5)) Val.poison", emit("%p = udiv i8 5, poison"))


class NegativeDisjointOr(unittest.TestCase):
    def test_disjoint_flag_recorded_without_overlap_judgment(self):
        # Overlapping operands keep `disjoint := true`; whether that
        # rejects is the checker's call, not the extractor's.
        self.assertIn("exact := false, disjoint := true",
                      emit("%p = or disjoint i8 3, 1"))
        self.assertIn("exact := false, disjoint := true",
                      emit("%p = or disjoint i8 1, 2"))
        self.assertNotIn("disjoint", emit("%p = or i8 1, 1"))


if __name__ == "__main__":
    unittest.main()
