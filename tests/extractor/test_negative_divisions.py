"""Negative soundness tests for divisions the main negative suites do
not pin: a zero divisor is `none` in Lean, so the extractor must
preserve it instead of replacing it with a nonzero witness, `exact`
must survive on quotient operations (and stay inert on remainders),
and negative signed literals must keep their sign so truncated
division is not rewritten as floored division. Each tampered
emission is paired with the untampered case."""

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


class NegativeDivisors(unittest.TestCase):
    def test_zero_divisor_is_preserved(self):
        # `udiv`/`sdiv`/`urem`/`srem` by zero rejects in Lean; a
        # substituted divisor would accept the instruction.
        for op in ("udiv", "sdiv", "urem", "srem"):
            with self.subTest(op=op):
                self.assertIn(binop(op, "nsw := false, nuw := false, exact := false", 8,
                                    "Val.int 8 (5)", "Val.int 8 (0)"),
                              emit(f"%r = {op} i8 5, 0"))

    def test_nonzero_divisor_is_unchanged(self):
        self.assertIn(binop("udiv", "nsw := false, nuw := false, exact := false", 8,
                            "Val.int 8 (7)", "Val.int 8 (3)"),
                      emit("%r = udiv i8 7, 3"))


class NegativeDivisionExact(unittest.TestCase):
    def test_exact_is_kept_on_quotients(self):
        # An inexact `exact` quotient defers to poison in Lean, so
        # dropping the flag would accept it.
        self.assertIn(binop("udiv", "nsw := false, nuw := false, exact := true", 8,
                            "Val.int 8 (7)", "Val.int 8 (3)"),
                      emit("%r = udiv exact i8 7, 3"))
        self.assertIn(binop("sdiv", "nsw := false, nuw := false, exact := true", 8,
                            "Val.int 8 (-6)", "Val.int 8 (4)"),
                      emit("%r = sdiv exact i8 -6, 4"))

    def test_exact_is_kept_on_remainders(self):
        # `exact` is inert on remainders in Lean, but it must still
        # survive extraction rather than being dropped or promoted.
        self.assertIn(binop("urem", "nsw := false, nuw := false, exact := true", 8,
                            "Val.int 8 (7)", "Val.int 8 (3)"),
                      emit("%r = urem exact i8 7, 3"))
        self.assertIn(binop("srem", "nsw := false, nuw := false, exact := true", 8,
                            "Val.int 8 (-6)", "Val.int 8 (4)"),
                      emit("%r = srem exact i8 -6, 4"))


class NegativeSignedLiterals(unittest.TestCase):
    def test_negative_operands_keep_their_sign(self):
        # Truncated remainders take the dividend's sign; flipping a
        # literal to its magnitude would change the Lean result.
        self.assertIn(binop("srem", "nsw := false, nuw := false, exact := false", 8,
                            "Val.int 8 (-6)", "Val.int 8 (4)"),
                      emit("%r = srem i8 -6, 4"))
        self.assertIn(binop("srem", "nsw := false, nuw := false, exact := false", 8,
                            "Val.int 8 (6)", "Val.int 8 (-4)"),
                      emit("%r = srem i8 6, -4"))
        self.assertIn(binop("srem", "nsw := false, nuw := false, exact := false", 8,
                            "Val.int 8 (-6)", "Val.int 8 (-4)"),
                      emit("%r = srem i8 -6, -4"))
        self.assertIn(binop("sdiv", "nsw := false, nuw := false, exact := false", 8,
                            "Val.int 8 (-6)", "Val.int 8 (3)"),
                      emit("%r = sdiv i8 -6, 3"))


class NegativeDivisionOperands(unittest.TestCase):
    def test_undef_and_poison_operands_are_preserved(self):
        self.assertIn(binop("udiv", "nsw := false, nuw := false, exact := false", 8,
                            "Val.poison", "Val.int 8 (3)"),
                      emit("%r = udiv i8 poison, 3"))
        self.assertIn(binop("udiv", "nsw := false, nuw := false, exact := false", 8,
                            "Val.undef", "Val.int 8 (0)"),
                      emit("%r = udiv i8 undef, 0"))

    def test_missing_operand_is_extram_not_a_division(self):
        self.assertIn('Instr.extram "other" 0 Val.undef Val.undef',
                      emit("%r = udiv i8 7"))
        self.assertNotIn("Instr.binop", emit("%r = udiv i8 7"))


if __name__ == "__main__":
    unittest.main()
