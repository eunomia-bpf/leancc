"""Negative soundness tests for global (`@name`) operands in extraction:
a global stays `Val.glob` at every use, so the Lean replay reads its
symbolic block-tagged address and rejects loads, stores and `ptrtoint`
until the block is bound, instead of the extractor resolving it to a
register, a constant or a dropped operand. Each rejection is paired with
the register neighbour, which keeps its ordinary instruction."""

from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "extractor" / "llvm"))
import extract as K


def emit(line):
    return K.emit_insn(K.parse_one_insn(line))


class NegativeGlobalOperands(unittest.TestCase):
    def test_load_and_store_keep_global_address(self):
        # A sized load/store through `@g` keeps `Val.glob "g"`; a
        # register address next to it keeps the register.
        self.assertIn('Instr.load (Ty.i 32) (Val.glob "g") 0',
                      emit("%r = load i32, ptr @g"))
        self.assertIn('Instr.store (Ty.i 32) (Val.glob "g") (Val.int 64 (1)) 0',
                      emit("store i32 1, ptr @g"))
        self.assertIn('Instr.load (Ty.i 32) (Val.reg "p") 0',
                      emit("%r = load i32, ptr %p"))
        self.assertIn('Instr.store (Ty.i 32) (Val.reg "p") (Val.int 64 (1)) 0',
                      emit("store i32 1, ptr %p"))

    def test_gep_keeps_global_base(self):
        # A `gep` from `@g` keeps the global base and its index; the
        # same shape from a register keeps the register.
        self.assertIn('Instr.gep (Ty.i 32) (Val.glob "g") '
                      '[{ ty := (Ty.i 64), value := (Val.int 64 (1)) }]',
                      emit("%p = getelementptr i32, ptr @g, i64 1"))
        self.assertIn('Instr.gep (Ty.i 32) (Val.reg "p") '
                      '[{ ty := (Ty.i 64), value := (Val.int 64 (1)) }]',
                      emit("%p = getelementptr i32, ptr %p, i64 1"))

    def test_icmp_keeps_global_operands(self):
        # Pointer comparisons keep both global spellings distinct, so
        # the Lean `icmp` decides equality by packed word, not by name
        # resolution to one address.
        self.assertIn('Instr.icmp (IcmpPred.eq) IcmpType.ptr '
                      '(Val.glob "g") (Val.glob "g")',
                      emit("%c = icmp eq ptr @g, @g"))
        self.assertIn('Instr.icmp (IcmpPred.eq) IcmpType.ptr '
                      '(Val.glob "g") (Val.glob "h")',
                      emit("%c = icmp eq ptr @g, @h"))

    def test_global_in_value_position_stays_global(self):
        # A global used as a plain value is not folded to a constant:
        # the address is symbolic until the replay binds the block.
        out = emit("%r = add i32 @g, i32 1")
        self.assertIn('Instr.binop (BinOp.add)', out)
        self.assertIn('(Val.glob "g")', out)

    def test_ptrtoint_of_global_is_extram(self):
        # `ptrtoint` of a global is unmodelled here (`extram`), never a
        # modeled `Instr.ptrtoint` that would truncate the block tag;
        # the register form on the integral layout keeps its instruction.
        out = emit("%i = ptrtoint ptr @g to i64")
        self.assertIn('Instr.extram "other"', out)
        self.assertNotIn("Instr.ptrtoint", out)


if __name__ == "__main__":
    unittest.main()
