"""Negative soundness tests for `icmp samesign` emission the main suites
do not pin: a `samesign` comparison on a vector, aggregate, pointer or
width-0 type, and one with an unknown predicate or a wrong operand
count, must degrade to `extram` instead of being emitted as a scalar
`icmpSameSign` at a guessed width. Each rejection is paired with the
well-formed scalar emission, whose flag and width are kept verbatim."""

from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "extractor" / "llvm"))
import extract as K


def emit(line):
    return K.emit_insn(K.parse_one_insn(line))


class NegativeSameSignEmission(unittest.TestCase):
    def test_non_scalar_types_are_extram(self):
        # Vectors, aggregates, pointers and width 0 have no sign bit in
        # the scalar model: none may be emitted as `icmpSameSign`.
        for line in ("%r = icmp samesign ult <4 x i32> %a, <4 x i32> %b",
                     "%r = icmp samesign ult { i32, i32 } %a, %b",
                     "%r = icmp samesign ult ptr %p, %q",
                     "%r = icmp samesign ult i0 %a, i0 %b"):
            out = emit(line)
            self.assertIn('Instr.extram "unsupported comparison"', out, line)
            self.assertNotIn("icmpSameSign", out, line)

    def test_malformed_predicate_or_arity_is_extram(self):
        # An unknown predicate and a one- or three-operand form carry no
        # checkable comparison; they must not fall back to `icmp`.
        for line in ("%r = icmp samesign foo i32 %a, 1",
                     "%r = icmp samesign ult i32 %a",
                     "%r = icmp samesign ult i32 %a, 1, 2"):
            out = emit(line)
            self.assertIn('Instr.extram "other"', out, line)
            self.assertNotIn("icmp", out.replace("extram", ""), line)

    def test_scalar_samesign_keeps_flag_and_width(self):
        # The untampered scalar form keeps both the flag and its width.
        self.assertIn("Instr.icmpSameSign (IcmpPred.ult) 32", emit(
            "%r = icmp samesign ult i32 %a, 1"))
        self.assertIn("Instr.icmpSameSign (IcmpPred.sgt) 8", emit(
            "%r = icmp samesign sgt i8 %a, 1"))


if __name__ == "__main__":
    unittest.main()
