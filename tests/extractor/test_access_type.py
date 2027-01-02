"""Accesses the evaluator cannot size must not become 8-byte pointer accesses."""

from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "extractor" / "llvm"))
import extract as K


def emit(line):
    return K.emit_insn(K.parse_one_insn(line))


class AccessTypeTest(unittest.TestCase):
    def test_unsized_accesses_have_no_result(self):
        for line in (
                "store float %v, ptr %p, align 4",
                "store <4 x i32> %v, ptr %p, align 16",
                "store { i64, i64 } %v, ptr %p, align 8",
                "%r = load double, ptr %p, align 8",
                "%r = load volatile [2 x i64], ptr %p, align 8",
                "%r = load <2 x ptr>, ptr %p, align 16",
                "%r = load ptr addrspace(270), ptr %p, align 4",
                "%r = getelementptr inbounds float, ptr %p, i64 1",
                "%r = getelementptr <4 x i32>, ptr %p, i64 1"):
            with self.subTest(line=line):
                self.assertIn(K.UNSIZED, emit(line))
                self.assertNotIn("Ty.ptr", emit(line))

    def test_sized_accesses_are_unchanged(self):
        for line, body in (
                ("%r = load i32, ptr %p, align 4", "Instr.load (Ty.i 32)"),
                # A volatile access has no ordering in the scalar model:
                # it degrades to `extram`, never to a plain load.
                ("%r = load volatile i8, ptr %p, align 1", 'Instr.extram "ordered memory access"'),
                ("%r = load ptr, ptr %p, align 8", "Instr.load Ty.ptr"),
                ("store i16 %v, ptr %p, align 2", "Instr.store (Ty.i 16)"),
                ("store ptr %v, ptr %p, align 8", "Instr.store Ty.ptr"),
                ("%r = getelementptr i32, ptr %p, i64 1", "Instr.gep (Ty.i 32)")):
            with self.subTest(line=line):
                self.assertIn(body, emit(line))
                self.assertNotIn(K.UNSIZED, emit(line))

    def test_float_constants_are_not_integers(self):
        # Decimal and hexadecimal spellings used to read as 2 and 0.
        for literal in ("2.500000e+00", "-1.000000e+00", "0x3FB999999999999A",
                        "0xH3C00", "0xK3FFF8000000000000000"):
            for line in (
                    f"%r = select i1 %c, double {literal}, double %v",
                    f"%r = phi double [ {literal}, %entry ]",
                    f"%r = freeze double {literal}",
                    f"%r = call double @g(double {literal})"):
                with self.subTest(line=line):
                    self.assertIn(K.UNSIZED, emit(line))
                    self.assertNotIn("Val.int", emit(line))
            with self.subTest(ret=literal):
                ins = K.parse_one_insn(f"ret double {literal}")
                self.assertEqual(ins["v"], literal)
                self.assertEqual(K.lean_val(ins["v"]), K.UNSIZED)

    def test_integer_operands_keep_their_width(self):
        for width in (8, 64):
            self.assertIn(f"Val.int {width} ({2**width - 7})",
                          emit(f"%r = call i64 @g(i{width} -7)"))
        self.assertIn("Val.int 64 (9)", emit("%r = phi i64 [ 9, %entry ]"))


if __name__ == "__main__":
    unittest.main()
