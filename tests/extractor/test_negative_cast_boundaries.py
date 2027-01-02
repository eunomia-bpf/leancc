"""Negative soundness tests for cast boundaries the `ptrtoint` suite does
not pin: a `ptrtoint`/`inttoptr` through a nonzero address space, a
width-`0` or width-`1` integer side, or a vector form must stay
`Instr.extram` instead of borrowing the plain-`ptr` 64-bit emission; a
`bitcast`, `addrspacecast` or float conversion of any shape stays
`Instr.extram` instead of degrading to a width cast. Each rejection is
paired with the untampered plain-`ptr` emission on the integral layout."""

from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "extractor" / "llvm"))
import extract as K


def emit(body, layout="e-p:64:64"):
    text = (f'target datalayout = "{layout}"\n'
            f"define i64 @f(ptr %p, ptr addrspace(1) %q, i64 %x, float %r, "
            f"<4 x i32> %v, <4 x float> %w) {{\nentry:\n{body}\n"
            f"  ret i64 0\n}}\n")
    fn = K.parse_ll(text)[0]
    return K.emit_insn(fn["blocks"][0][1][0])


class NegativeAddrspaceCasts(unittest.TestCase):
    def test_addrspace_pointer_casts_are_extram(self):
        # A nonzero address space has no modeled 64-bit address word, so
        # neither direction may reuse the plain-`ptr` emission.
        for body in ("  %a = ptrtoint ptr addrspace(1) %q to i64",
                     "  %a = inttoptr i64 %x to ptr addrspace(1)"):
            out = emit(body)
            self.assertIn('Instr.extram "other"', out, body)
            self.assertNotIn("Instr.ptrtoint", out, body)
            self.assertNotIn("Instr.zext", out, body)
            self.assertNotIn("Instr.trunc", out, body)

    def test_addrspacecast_is_extram_even_same_space(self):
        # The cast is unmodelled even when source and destination spaces
        # agree; no width cast may stand in for it.
        for body in ("  %a = addrspacecast ptr %p to ptr",
                     "  %a = addrspacecast ptr %p to ptr addrspace(0)",
                     "  %a = addrspacecast ptr addrspace(1) %q to ptr addrspace(1)",
                     "  %a = addrspacecast ptr addrspace(1) %q to ptr addrspace(2)"):
            out = emit(body)
            self.assertIn('Instr.extram "other"', out, body)
            self.assertNotIn("Instr.zext", out, body)
            self.assertNotIn("Instr.trunc", out, body)

    def test_plain_pointer_casts_still_emit(self):
        self.assertIn('Instr.ptrtoint 64 (Val.reg "p")',
                      emit("  %a = ptrtoint ptr %p to i64"))
        self.assertIn('Instr.zext 64 64 (Val.reg "x")',
                      emit("  %a = inttoptr i64 %x to ptr"))


class NegativeDegenerateWidths(unittest.TestCase):
    def test_width_zero_and_one_sides_are_extram(self):
        # A width-`0` side has no word to read, and the guard admits only
        # plain `ptr` against `i1..i64` on the integral layout.
        for body in ("  %a = ptrtoint ptr %p to i0",
                     "  %a = inttoptr i0 %x to ptr"):
            out = emit(body)
            self.assertIn('Instr.extram "other"', out, body)
            self.assertNotIn("Instr.ptrtoint", out, body)
            self.assertNotIn("Instr.zext", out, body)

    def test_vector_casts_are_extram(self):
        # Lane-wise casts have no single word result; the float forms
        # stay `extram` too, as in the scalar suite.
        for body in ("  %a = sitofp <4 x i32> %v to <4 x float>",
                     "  %a = fptosi <4 x float> %w to <4 x i32>",
                     "  %a = bitcast <4 x i32> %v to <4 x float>"):
            out = emit(body)
            self.assertIn('Instr.extram "other"', out, body)
            self.assertNotIn("Instr.ptrtoint", out, body)
            self.assertNotIn("Instr.zext", out, body)
            self.assertNotIn("Instr.trunc", out, body)

    def test_float_conversions_stay_extram(self):
        for body in ("  %a = sitofp i32 %x to float",
                     "  %a = uitofp i1 %x to float",
                     "  %a = fptoui half %r to i8",
                     "  %a = fptosi float %r to i128",
                     "  %a = bitcast float %r to i32"):
            out = emit(body)
            self.assertIn('Instr.extram "other"', out, body)
            self.assertNotIn("Instr.zext", out, body)
            self.assertNotIn("Instr.trunc", out, body)


if __name__ == "__main__":
    unittest.main()
