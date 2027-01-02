"""Negative soundness tests for memory-access lowering: an access whose
type the scalar model cannot size, an ordered store, or an allocation of
an unsized element must never become a modeled `load`/`store`/`alloca`
that a checker could accept. Unsized accesses degrade to the `<unsized>`
sentinel (no emitted instruction defines it, so the Lean replay rejects
the address), ordered stores degrade to an unread `undef` store, and
unsized allocations degrade to `extram`. Each refusal is paired with the
sized neighbour that keeps its real instruction, so the degradation is
attributable to the type or ordering, not to the access shape.
"""

from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "extractor" / "llvm"))
import extract as K


def emit(line):
    return K.emit_insn(K.parse_one_insn(line))


class NegativeMemoryAccess(unittest.TestCase):
    def test_unsized_load_and_store_use_unsized_sentinel(self):
        # Float, aggregate and vector pointee types have no byte size in
        # the model: both directions emit `Ty.i 8` over `<unsized>`, never
        # a guessed width over the real pointer.
        for line in ("%r = load float, ptr %p",
                     "%r = load [2 x i32], ptr %p",
                     "%r = load <2 x i32>, ptr %p",
                     "%r = load { i32, i32 }, ptr %p"):
            with self.subTest(line=line):
                out = emit(line)
                self.assertIn('Instr.load (Ty.i 8) (Val.reg "<unsized>") 0', out)
                self.assertNotIn('(Val.reg "p")', out)
        for line in ("store float %x, ptr %p",
                     "store [2 x i32] %x, ptr %p",
                     "store <2 x i32> %x, ptr %p"):
            with self.subTest(line=line):
                out = emit(line)
                self.assertIn('Instr.store (Ty.i 8) (Val.reg "<unsized>") (Val.reg "<unsized>") 0', out)
                self.assertNotIn('(Val.reg "p")', out)
                self.assertNotIn('(Val.reg "x")', out)
        # A sized load/store next to them keeps its real type and operands.
        self.assertIn('Instr.load (Ty.i 32) (Val.reg "p") 0', emit("%r = load i32, ptr %p"))
        self.assertIn('Instr.store (Ty.i 32) (Val.reg "p") (Val.reg "x") 0',
                      emit("store i32 %x, ptr %p"))

    def test_ordered_store_is_unread_not_a_plain_store(self):
        # The scalar replay does not model ordering: an ordered store
        # degrades to an `undef` address/value instead of a plain store a
        # checker could accept as an ordinary write.
        out = emit("store atomic i32 %x, ptr %p seq_cst")
        self.assertIn("Instr.store (Ty.i 64) Val.undef Val.undef 0", out)
        self.assertNotIn('(Val.reg "p")', out)
        self.assertNotIn('(Val.reg "x")', out)
        # The unordered neighbour keeps its real store.
        self.assertIn('Instr.store (Ty.i 32) (Val.reg "p") (Val.reg "x") 0',
                      emit("store i32 %x, ptr %p"))
        self.assertIsNone(K.memory_operands("store atomic i32 %x, ptr %p seq_cst"))

    def test_unsized_alloca_is_extram_not_a_guessed_allocation(self):
        # Float and vector element types have no allocation extent, so
        # they degrade to `extram` rather than a guessed 8-byte block.
        for line in ("%p = alloca float", "%p = alloca <2 x i32>"):
            with self.subTest(line=line):
                self.assertIn('Instr.extram "unresolved alloca type" 0 Val.undef Val.undef',
                              emit(line))
                self.assertNotIn("Instr.alloca", emit(line))
        # Sized allocations keep their element type and count verbatim.
        self.assertIn("Instr.alloca (Ty.i 32) (some (Val.int 64 0))",
                      emit("%p = alloca i32, i64 0"))
        self.assertIn('Instr.alloca (Ty.i 32) (some (Val.reg "n"))',
                      emit("%p = alloca i32, i64 %n"))
        self.assertIn("Instr.alloca (Ty.arr 4 (Ty.i 32)) none",
                      emit("%p = alloca [4 x i32]"))

    def test_alignment_does_not_widen_the_access(self):
        # `align` is dropped, not folded into the width: an aligned `i32`
        # access still emits an `i32` load/store, never a wider one.
        self.assertIn('Instr.load (Ty.i 32) (Val.reg "p") 0',
                      emit("%r = load i32, ptr %p, align 4"))
        self.assertIn('Instr.store (Ty.i 32) (Val.reg "p") (Val.reg "x") 0',
                      emit("store i32 %x, ptr %p, align 4"))
        self.assertNotIn("Ty.i 64", emit("%r = load i32, ptr %p, align 4"))


if __name__ == "__main__":
    unittest.main()
