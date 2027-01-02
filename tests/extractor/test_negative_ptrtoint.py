"""Negative soundness tests for pointer/integer cast extraction: a
`ptrtoint` only becomes `Instr.ptrtoint` on an integral 64-bit layout with
a destination of at most 64 bits, an `inttoptr` only becomes a width
extension on the same layout, and every other cast form (bitcast, float
conversions, address-space casts) stays `Instr.extram` rather than a
truncation that would hide a block tag. Each rejection is paired with the
untampered emission on the integral layout."""

from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "extractor" / "llvm"))
import extract as K


def emit(body, layout="e-p:64:64"):
    text = (f'target datalayout = "{layout}"\n'
            f"define i64 @f(ptr %p, i64 %x) {{\nentry:\n{body}\n  ret i64 0\n}}\n")
    fn = K.parse_ll(text)[0]
    return K.emit_insn(fn["blocks"][0][1][0])


class NegativePtrtointLayouts(unittest.TestCase):
    def test_integral_layout_emits_ptrtoint(self):
        self.assertIn('Instr.ptrtoint 64 (Val.reg "p")',
                      emit("  %a = ptrtoint ptr %p to i64"))
        self.assertIn('Instr.ptrtoint 32 (Val.reg "p")',
                      emit("  %a = ptrtoint ptr %p to i32"))

    def test_wider_destination_is_extram(self):
        # A destination wider than the pointer has no modeled address word.
        out = emit("  %a = ptrtoint ptr %p to i128")
        self.assertIn('Instr.extram "other"', out)
        self.assertNotIn("Instr.ptrtoint", out)

    def test_non_integral_and_narrow_layouts_are_extram(self):
        for layout in ("e-p:64:64-ni:0", "e-p:32:32"):
            out = emit("  %a = ptrtoint ptr %p to i64", layout)
            self.assertIn('Instr.extram "other"', out, layout)
            self.assertNotIn("Instr.ptrtoint", out, layout)


class NegativeInttoptrLayouts(unittest.TestCase):
    def test_integral_layout_emits_width_extension(self):
        self.assertIn('Instr.zext 64 64 (Val.reg "x")',
                      emit("  %a = inttoptr i64 %x to ptr"))
        self.assertIn('Instr.zext 32 64 (Val.reg "x")',
                      emit("  %a = inttoptr i32 %x to ptr"))

    def test_wider_source_is_extram(self):
        # An i128 source has no 64-bit word to extend from.
        out = emit("  %a = inttoptr i128 %x to ptr")
        self.assertIn('Instr.extram "other"', out)
        self.assertNotIn("Instr.zext", out)

    def test_non_integral_and_narrow_layouts_are_extram(self):
        for layout in ("e-p:64:64-ni:0", "e-p:32:32"):
            out = emit("  %a = inttoptr i64 %x to ptr", layout)
            self.assertIn('Instr.extram "other"', out, layout)
            self.assertNotIn("Instr.zext", out, layout)


class NegativeOtherCasts(unittest.TestCase):
    def test_bitcast_and_float_casts_are_extram(self):
        for body in (
                "  %a = bitcast ptr %p to i64",
                "  %a = bitcast i64 %x to ptr",
                "  %a = bitcast i64 %x to i32",
                "  %a = sitofp i32 %x to float",
                "  %a = fptosi float %x to i32",
                "  %a = addrspacecast ptr %p to ptr addrspace(1)"):
            out = emit(body)
            self.assertIn('Instr.extram "other"', out, body)
            self.assertNotIn("Instr.ptrtoint", out, body)
            self.assertNotIn("Instr.zext", out, body)
            self.assertNotIn("Instr.trunc", out, body)

if __name__ == "__main__":
    unittest.main()
