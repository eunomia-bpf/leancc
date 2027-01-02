"""Negative soundness tests for `getelementptr` lowering: a field index
past the end of an aggregate, an index on a non-64-bit pointer target, and
a base in a non-64-bit address space must never become a modeled `gep` a
checker could accept. The out-of-range field degrades to `extram`, the
narrow target degrades to the unsupported-index-width `extram`, and the
foreign base becomes `Val.poison` so the Lean `gep` defers to poison.
Each refusal is paired with the in-range neighbour that keeps its real
`Instr.gep`, so the degradation is attributable to the index, target, or
address space, not to the `gep` shape.
"""

from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "extractor" / "llvm"))
import extract as K


def emit(gep, layout="e-p:64:64-i64:64", param="ptr %p", ret_ty="ptr"):
    fn, = K.parse_ll(f'target datalayout = "{layout}"\n'
                     f'define {ret_ty} @run({param}) {{\nentry:\n'
                     f'  %v = {gep}\n  ret {ret_ty} %v\n}}\n')
    return K.emit_insn(fn["blocks"][0][1][0])


class NegativeGep(unittest.TestCase):
    def test_field_past_end_is_extram_not_a_gep(self):
        # `[2 x i32]` has fields 0 and 1: index 2 resolves to no byte
        # offset, so the instruction degrades to `extram` instead of
        # guessing the next field's address.
        out = emit("getelementptr [2 x i32], ptr %p, i64 0, i32 2")
        self.assertIn('Instr.extram "unresolved aggregate"', out)
        self.assertNotIn("Instr.gep", out)
        # The in-range field keeps its real byte offset (4 bytes in).
        good = emit("getelementptr [2 x i32], ptr %p, i64 0, i32 1")
        self.assertIn('Instr.gep (Ty.i 8) (Val.reg "p") '
                      '[{ ty := Ty.i 64, value := Val.int 64 4 }]', good)

    def test_narrow_target_gep_is_extram_not_a_gep(self):
        # On a 32-bit pointer target a 64-bit index would carry into the
        # high bits of the address, so the whole `gep` degrades to the
        # unsupported-index-width `extram`, never a modeled `Instr.gep`.
        out = emit("getelementptr i32, ptr %p, i64 1", "e-p:32:32-i32:32")
        self.assertIn('Instr.extram "unsupported index width"', out)
        self.assertNotIn("Instr.gep", out)
        # The same `gep` on a 64-bit target keeps its real instruction.
        good = emit("getelementptr i32, ptr %p, i64 1")
        self.assertIn('Instr.gep (Ty.i 32) (Val.reg "p") '
                      '[{ ty := (Ty.i 64), value := (Val.int 64 (1)) }]', good)

    def test_foreign_address_space_base_is_poison(self):
        # An addrspace(1) base has no scalar word form: the base is
        # `Val.poison`, so the Lean `gep` defers to poison rather than
        # treating the base as a block-0 word.
        out = emit("getelementptr i32, ptr %p addrspace(1), i64 1")
        self.assertIn("Instr.gep (Ty.i 32) Val.poison", out)
        self.assertNotIn('(Val.reg "p")', out)
        # The default-address-space neighbour keeps the real base.
        self.assertIn('(Val.reg "p")', emit("getelementptr i32, ptr %p, i64 1"))

    def test_non_integral_addrspace_gep_is_extram_not_a_gep(self):
        # A 64-bit `addrspace(1)` with `ni:1` has no byte-offset word
        # model, so a scalar GEP through it degrades to `extram` instead
        # of reusing the address-space-0 form. The default layout and the
        # `p1:64:64` control both keep the real `Instr.gep`.
        out = emit("getelementptr i32, ptr addrspace(1) %p, i64 1",
                   "e-p:64:64-p1:64:64-ni:1",
                   param="ptr addrspace(1) %p", ret_ty="ptr addrspace(1)")
        self.assertIn('Instr.extram "unsupported address space"', out)
        self.assertNotIn("Instr.gep", out)
        self.assertIn('Instr.gep (Ty.i 32) (Val.reg "p")',
                      emit("getelementptr i32, ptr addrspace(1) %p, i64 1",
                           "e-p:64:64-p1:64:64",
                           param="ptr addrspace(1) %p", ret_ty="ptr addrspace(1)"))
        self.assertIn('Instr.gep (Ty.i 32) (Val.reg "p")',
                      emit("getelementptr i32, ptr %p, i64 1"))

    def test_aggregate_addrspace_gep_is_extram_not_a_gep(self):
        # The aggregate path must refuse a non-integral address space
        # too: a struct field index is a byte offset only when the
        # pointer model is established for that space.
        out = emit("getelementptr %pair, ptr addrspace(1) %p, i64 0, i32 1",
                   "e-p:64:64-p1:64:64-ni:1",
                   param="ptr addrspace(1) %p", ret_ty="ptr addrspace(1)")
        self.assertIn('Instr.extram "unsupported address space"', out)
        self.assertNotIn("Instr.gep", out)

    def test_narrow_index_addrspace_gep_is_extram_not_a_gep(self):
        # A 32-bit index in `addrspace(1)` wraps inside the low bits of
        # the address, so the width refusal applies regardless of the
        # address space.
        out = emit("getelementptr i32, ptr addrspace(1) %p, i64 1",
                   "e-p:64:64-p1:64:64:64:32",
                   param="ptr addrspace(1) %p", ret_ty="ptr addrspace(1)")
        self.assertIn('Instr.extram "unsupported index width"', out)
        self.assertNotIn("Instr.gep", out)

    def test_register_index_keeps_its_operand(self):
        # A register index is not a tampered constant: it stays a `gep`
        # step reading the register, so the rejection axis is the index
        # value at replay, not the lowering.
        out = emit("getelementptr i32, ptr %p, i64 %k")
        self.assertIn('(Val.reg "k")', out)
        self.assertIn('Instr.gep (Ty.i 32) (Val.reg "p")', out)


if __name__ == "__main__":
    unittest.main()
