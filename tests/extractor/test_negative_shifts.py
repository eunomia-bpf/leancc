"""Negative soundness tests for shifts the main negative suites do not
pin: a shift amount at or above the width is UB in Lean, so the
extractor must preserve it verbatim instead of masking it to the
width, `nsw`/`nuw`/`exact` and the `disjoint` flag must survive
extraction, and an `undef`/`poison` operand must stay distinct. Each
tampered emission is paired with the untampered in-width case the
Lean checker accepts."""

from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "extractor" / "llvm"))
import extract as K


def emit(line):
    return K.emit_insn(K.parse_one_insn(line))


def val(x):
    return x if x in ("Val.undef", "Val.poison") else f"({x})"


def binop(op, flags, width, lhs, rhs):
    return (f"Instr.binop (BinOp.{op}) {{ {flags} }} {width} "
            f"{val(lhs)} {val(rhs)}")


class NegativeShiftAmounts(unittest.TestCase):
    def test_amount_at_or_above_width_is_preserved(self):
        # `shl i8 1, 8` defers to poison in Lean; masking the amount
        # to 0 would turn a rejected instruction into a word.
        self.assertIn(binop("shl", "nsw := false, nuw := false, exact := false", 8,
                            "Val.int 8 (1)", "Val.int 8 (8)"),
                      emit("%r = shl i8 1, 8"))
        self.assertIn(binop("lshr", "nsw := false, nuw := false, exact := false", 8,
                            "Val.int 8 (128)", "Val.int 8 (8)"),
                      emit("%r = lshr i8 128, 8"))
        self.assertIn(binop("ashr", "nsw := false, nuw := false, exact := false", 8,
                            "Val.int 8 (255)", "Val.int 8 (9)"),
                      emit("%r = ashr i8 255, 9"))
        # An amount far above the width is not reduced modulo the width.
        self.assertIn(binop("shl", "nsw := false, nuw := false, exact := false", 8,
                            "Val.int 8 (1)", "Val.int 8 (256)"),
                      emit("%r = shl i8 1, 256"))

    def test_amount_below_width_is_unchanged(self):
        self.assertIn(binop("shl", "nsw := false, nuw := false, exact := false", 8,
                            "Val.int 8 (1)", "Val.int 8 (7)"),
                      emit("%r = shl i8 1, 7"))
        self.assertIn(binop("lshr", "nsw := false, nuw := false, exact := false", 8,
                            "Val.int 8 (128)", "Val.int 8 (7)"),
                      emit("%r = lshr i8 128, 7"))

    def test_width_zero_shift_is_preserved_not_defaulted(self):
        # Width `0` has no in-width amount; the extractor must not
        # widen it to 32, where `0` would become a legal shift.
        self.assertIn(binop("shl", "nsw := false, nuw := false, exact := false", 0,
                            "Val.int 0 (1)", "Val.int 0 (0)"),
                      emit("%r = shl i0 1, 0"))


class NegativeShiftFlags(unittest.TestCase):
    def test_nsw_and_nuw_are_kept(self):
        self.assertIn(binop("shl", "nsw := true, nuw := false, exact := false", 8,
                            "Val.int 8 (64)", "Val.int 8 (1)"),
                      emit("%r = shl nsw i8 64, 1"))
        self.assertIn(binop("shl", "nsw := false, nuw := true, exact := false", 8,
                            "Val.int 8 (128)", "Val.int 8 (1)"),
                      emit("%r = shl nuw i8 128, 1"))
        # Both flags at once are not reduced to one.
        self.assertIn(binop("shl", "nsw := true, nuw := true, exact := false", 8,
                            "Val.int 8 (1)", "Val.int 8 (1)"),
                      emit("%r = shl nsw nuw i8 1, 1"))

    def test_exact_is_kept_on_shifts(self):
        self.assertIn(binop("lshr", "nsw := false, nuw := false, exact := true", 8,
                            "Val.int 8 (4)", "Val.int 8 (1)"),
                      emit("%r = lshr exact i8 4, 1"))
        self.assertIn(binop("ashr", "nsw := false, nuw := false, exact := true", 8,
                            "Val.int 8 (3)", "Val.int 8 (1)"),
                      emit("%r = ashr exact i8 3, 1"))

    def test_disjoint_is_kept_on_or_only(self):
        # Overlapping `disjoint` operands defer to poison in Lean, so
        # dropping the flag would accept them.
        self.assertIn(binop("or", "nsw := false, nuw := false, exact := false, disjoint := true", 8,
                            "Val.int 8 (1)", "Val.int 8 (1)"),
                      emit("%r = or disjoint i8 1, 1"))
        self.assertIn(binop("or", "nsw := false, nuw := false, exact := false, disjoint := true", 8,
                            "Val.int 8 (1)", "Val.int 8 (2)"),
                      emit("%r = or disjoint i8 1, 2"))
        # The flag-free `or` stays flag-free: disjointness is not
        # inferred from the operands.
        self.assertIn(binop("or", "nsw := false, nuw := false, exact := false", 8,
                            "Val.int 8 (1)", "Val.int 8 (1)"),
                      emit("%r = or i8 1, 1"))


class NegativeShiftOperands(unittest.TestCase):
    def test_undef_and_poison_operands_are_preserved(self):
        self.assertIn(binop("shl", "nsw := false, nuw := false, exact := false", 8,
                            "Val.undef", "Val.int 8 (8)"),
                      emit("%r = shl i8 undef, 8"))
        self.assertIn(binop("shl", "nsw := false, nuw := false, exact := false", 8,
                            "Val.poison", "Val.int 8 (1)"),
                      emit("%r = shl i8 poison, 1"))

    def test_missing_operand_is_extram_not_a_shift(self):
        # A one-operand shift has no second operand to defer on, so
        # it must not become a `binop` with a guessed amount.
        self.assertIn('Instr.extram "other" 0 Val.undef Val.undef',
                      emit("%r = shl i8 1"))
        self.assertNotIn("Instr.binop", emit("%r = shl i8 1"))


if __name__ == "__main__":
    unittest.main()
