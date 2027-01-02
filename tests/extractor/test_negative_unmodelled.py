"""Negative soundness tests for unmodelled instruction families: an
atomic, floating-point, variadic, vector-lane or exception instruction must
never be lowered to a modeled instruction that computes a word, reads or
writes memory, or jumps. Every such instruction degrades to `Instr.extram`,
which the Lean semantics rejects, and the untampered integer neighbours
still emit their real instructions, so a refusal is attributable to the
unmodelled family, not to a wholesale refusal of the instruction shape.
"""

from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "extractor" / "llvm"))
import extract as K


def emit(line):
    return K.emit_insn(K.parse_one_insn(line))


def op(line):
    return K.parse_one_insn(line)["op"]


class NegativeUnmodelledFamilies(unittest.TestCase):
    def test_atomic_operations_are_extram_not_loads_or_stores(self):
        # `atomicrmw`/`cmpxchg`/`fence` carry ordering and old-value
        # semantics the model does not have: none may become a load, a
        # store or a plain call that a checker could accept.
        for line in ("%r = atomicrmw add ptr %p, i32 1 seq_cst",
                     "%r = atomicrmw volatile xchg ptr %p, i32 1 monotonic",
                     "%r = cmpxchg ptr %p, i32 0, i32 1 seq_cst seq_cst",
                     "%r = cmpxchg weak volatile ptr %p, i32 0, i32 1 acquire release",
                     "fence seq_cst",
                     "fence acquire release"):
            with self.subTest(line=line):
                self.assertIn('Instr.extram "other" 0 Val.undef Val.undef', emit(line))
                self.assertNotIn("Instr.load", emit(line))
                self.assertNotIn("Instr.store", emit(line))
                self.assertNotIn("Instr.call", emit(line))
        self.assertEqual(op("%r = atomicrmw add ptr %p, i32 1 seq_cst"), "atomicrmw")
        self.assertEqual(op("fence seq_cst"), "fence")

    def test_float_operations_are_extram_not_binops(self):
        # Floating-point arithmetic and comparisons have no integer
        # `BinOp`/`IcmpPred` to lower onto.
        for line in ("%r = fadd double %a, double %b",
                     "%r = fmul float %a, float %b",
                     "%r = fdiv double %a, double %b",
                     "%r = fcmp olt double %a, double %b",
                     "%r = fptrunc double %a to float",
                     "%r = fpext float %a to double"):
            with self.subTest(line=line):
                self.assertIn('Instr.extram "other" 0 Val.undef Val.undef', emit(line))
                self.assertNotIn("Instr.binop", emit(line))
                self.assertNotIn("Instr.icmp", emit(line))

    def test_variadic_and_vector_lane_operations_are_extram(self):
        # `va_arg` reads a caller-supplied stack layout and the vector
        # lane operations index packed lanes the model does not track.
        for line in ("%r = va_arg ptr %ap, i32",
                     "%r = extractelement vector <2 x i32> %v, i32 0",
                     "%r = insertelement vector <2 x i32> %v, i32 1, i32 0",
                     "%r = shufflevector vector <2 x i32> %a, vector <2 x i32> %b, <2 x i32> zeroinitializer"):
            with self.subTest(line=line):
                self.assertIn('Instr.extram "other" 0 Val.undef Val.undef', emit(line))
                self.assertNotIn("Instr.extractvalue", emit(line))
                self.assertNotIn("Instr.insertvalue", emit(line))

    def test_exception_instructions_are_extram_not_terminators(self):
        # `landingpad`/`catchswitch`/`resume` would need exception
        # dispatch; none may become a `Term` that jumps to a handler.
        for line in ("%lp = landingpad { i8, i8* } cleanup",
                     "%cs = catchswitch to label %pad [i8* @__cxa_begin_catch]",
                     "resume i8* %p"):
            with self.subTest(line=line):
                self.assertIn('Instr.extram "other" 0 Val.undef Val.undef', emit(line))
        self.assertEqual(op("resume i8* %p"), "resume")
        self.assertEqual(op("%lp = landingpad { i8, i8* } cleanup"), "landingpad")
        self.assertEqual(op("%cs = catchswitch to label %pad [i8* @__cxa_begin_catch]"),
                         "catchswitch")

    def test_untampered_integer_neighbours_still_emit(self):
        # The families above are refused, not the whole extractor: an
        # integer add, a load and a store next to them keep their forms.
        self.assertIn("Instr.binop (BinOp.add)", emit("%r = add i32 %a, i32 1"))
        self.assertIn("Instr.load (Ty.i 32)", emit("%r = load i32, ptr %p"))
        self.assertIn("Instr.store (Ty.i 32)", emit("store i32 %x, ptr %p"))
        self.assertIn('Instr.extractvalue (Val.reg "p") 0',
                      emit("%r = extractvalue { i64, i1 } %p, 0"))


if __name__ == "__main__":
    unittest.main()
