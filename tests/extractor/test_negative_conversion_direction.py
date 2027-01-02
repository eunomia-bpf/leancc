"""Negative soundness tests for conversion *direction* the other negative
suites do not pin: a widening `trunc` and a narrowing `zext`/`sext` must
keep their declared source and destination widths verbatim, with their
flags intact, rather than being normalised to the narrowing or widening
form the instruction name suggests. Each emission is paired with the
same instruction at the opposite direction."""

from io import StringIO
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
for part in ("usecases/linux/scripts", "solver/flow", "extractor/llvm"):
    sys.path.insert(0, str(ROOT / part))
import extract as K


def parse(body, decl="define i32 @f(i32 %x)"):
    return K.parse_ll('target datalayout = "e-p:64:64-i64:64"\n'
                      f"{decl} {{\nentry:\n{body}\n}}\n")[0]


def emit(fn):
    out = StringIO()
    K.emit_lean_fn(out, fn)
    return out.getvalue().partition("\ndef asmSites_")[0]


class NegativeConversionDirectionEmission(unittest.TestCase):
    def test_widening_trunc_keeps_declared_widths(self):
        # A `trunc` to a wider type keeps both widths verbatim; the
        # evaluator applies the flag checks at the wider width.
        out = emit(parse("  %v = trunc i32 %x to i64\n  ret i32 %v"))
        self.assertIn("Instr.trunc 32 64 (Val.reg \"x\")", out)
        self.assertNotIn("Instr.trunc 64 32", out)

    def test_widening_trunc_keeps_flags(self):
        # `nsw`/`nuw` on a widening `trunc` survive emission: they are
        # not dropped as meaningless because nothing is discarded.
        out = emit(parse("  %v = trunc nsw nuw i32 %x to i64\n  ret i32 %v"))
        self.assertIn("Instr.trunc 32 64 (Val.reg \"x\") { nsw := true, nuw := true }", out)
        out = emit(parse("  %v = trunc nsw i32 %x to i64\n  ret i32 %v"))
        self.assertIn("Instr.trunc 32 64 (Val.reg \"x\") { nsw := true }", out)
        self.assertNotIn("nuw := true", out)

    def test_narrowing_zext_keeps_declared_widths_and_flag(self):
        # A `zext` to a narrower type keeps both widths and the `nneg`
        # flag; the flag tests the source sign bit, not the destination.
        out = emit(parse("  %v = zext nneg i64 %x to i32\n  ret i32 %v"))
        self.assertIn("Instr.zext 64 32 (Val.reg \"x\") true", out)
        out = emit(parse("  %v = zext i64 %x to i32\n  ret i32 %v"))
        self.assertIn("Instr.zext 64 32 (Val.reg \"x\")", out)
        self.assertNotIn("Instr.zext 64 32 (Val.reg \"x\") true", out)

    def test_narrowing_sext_keeps_declared_widths(self):
        # A `sext` to a narrower type keeps both widths verbatim; the
        # evaluator sign-extends from the source width first.
        out = emit(parse("  %v = sext i64 %x to i32\n  ret i32 %v"))
        self.assertIn("Instr.sext 64 32 (Val.reg \"x\")", out)
        self.assertNotIn("Instr.sext 32 64", out)

    def test_opposite_direction_neighbours_still_emit(self):
        # The widening neighbours keep their own widths, so a direction
        # swap is attributable to the tampered instruction, not to a
        # wholesale normalisation of conversions.
        self.assertIn("Instr.zext 32 64 (Val.reg \"x\")",
                      emit(parse("  %v = zext i32 %x to i64\n  ret i32 %v")))
        self.assertIn("Instr.sext 8 32 (Val.reg \"x\")",
                      emit(parse("  %v = sext i8 %x to i32\n  ret i32 %v")))
        self.assertIn("Instr.trunc 64 32 (Val.reg \"x\")",
                      emit(parse("  %v = trunc i64 %x to i32\n  ret i32 %v")))


if __name__ == "__main__":
    unittest.main()
