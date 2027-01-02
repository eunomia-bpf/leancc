"""Negative soundness tests for `getelementptr` indices reaching the Lean
checker through registers, poison and negative constants.

The Lean side pins the signed read of a register index (`tests/llvm/
NegativeGepIndex.lean`). This side pins what the extractor emits for the
same tampering: a scalar GEP keeps a register, poison, `undef` or negative
constant index as the declared index (so the checker, not the extractor,
rejects it), while an aggregate path whose final index is a negative
constant or `poison` cannot be folded to a byte offset and degrades to
`Instr.extram` rather than guessing an offset. Each degradation is paired
with the same path carrying a register or valid constant index, so a
change that folds or defaults the tampered index breaks this file.
"""

import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "extractor" / "llvm"))
import extract as K

TYPES = """
target datalayout = "e-p:64:64-i64:64"
%grid = type { i32, [3 x [5 x i16]] }
"""


def emit(gep, params="ptr %p, i64 %i, i32 %j"):
    fn, = K.parse_ll(f"{TYPES}define void @run({params}) {{\nentry:\n  %v = {gep}\n  ret void\n}}\n")
    return K.emit_insn(fn["blocks"][0][1][0])


class ScalarGepIndices(unittest.TestCase):
    def test_register_index_is_kept_as_register(self):
        # The signed read lives in the checker: the extractor must not
        # substitute a constant for the register index.
        out = emit("getelementptr inbounds i32, ptr %p, i64 %i")
        self.assertIn('Instr.gep (Ty.i 32) (Val.reg "p")', out)
        self.assertIn('{ ty := (Ty.i 64), value := (Val.reg "i") }', out)

    def test_poison_index_is_kept_as_poison(self):
        # A poison index must defer in the checker, not read as zero.
        out = emit("getelementptr inbounds i32, ptr %p, i64 poison")
        self.assertIn('{ ty := (Ty.i 64), value := Val.poison }', out)

    def test_undef_index_is_kept_as_undef(self):
        out = emit("getelementptr inbounds i32, ptr %p, i64 undef")
        self.assertIn('{ ty := (Ty.i 64), value := Val.undef }', out)

    def test_negative_constant_index_is_kept_signed(self):
        # The constant keeps its sign so `gepOf` rejects it on a null or
        # bounded base instead of wrapping to a huge positive offset.
        out = emit("getelementptr inbounds i32, ptr %p, i64 -1")
        self.assertIn('{ ty := (Ty.i 64), value := (Val.int 64 (-1)) }', out)

    def test_second_index_kept_with_register_first_index(self):
        out = emit("getelementptr inbounds i32, ptr %p, i64 %i, i32 2")
        self.assertIn('{ ty := (Ty.i 64), value := (Val.reg "i") }', out)
        self.assertIn('{ ty := (Ty.i 32), value := (Val.int 32 (2)) }', out)


class AggregateGepIndices(unittest.TestCase):
    def test_register_inner_index_scales_by_stride(self):
        # The untampered indexed aggregate path: one register index, folded
        # to a byte-array stride plus a constant displacement.
        out = emit("getelementptr inbounds %grid, ptr %p, i64 0, i32 1, i32 %j")
        self.assertIn("Instr.gep (Ty.arr 10 (Ty.i 8)) (Val.reg \"p\")", out)
        self.assertIn('{ ty := (Ty.i 32), value := (Val.reg "j") }', out)
        self.assertIn('{ ty := Ty.i 64, value := Val.int 64 4 }', out)

    def test_negative_inner_index_degrades_to_extram(self):
        # A negative constant cannot be folded into a byte offset; it must
        # not become a stride-scaled gep that wraps backwards.
        out = emit("getelementptr inbounds %grid, ptr %p, i64 0, i32 1, i32 -1")
        self.assertIn('Instr.extram "unresolved aggregate"', out)
        self.assertNotIn("Instr.gep", out)

    def test_poison_inner_index_degrades_to_extram(self):
        out = emit("getelementptr inbounds %grid, ptr %p, i64 0, i32 1, i32 poison")
        self.assertIn('Instr.extram "unresolved aggregate"', out)
        self.assertNotIn("Instr.gep", out)


if __name__ == "__main__":
    unittest.main()
