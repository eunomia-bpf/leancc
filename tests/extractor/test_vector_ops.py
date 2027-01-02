"""Vector operations must not be evaluated as one scalar operation."""

from io import StringIO
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "extractor" / "llvm"))
import extract as K


NO_RESULT = 'Instr.freeze (Ty.i 1) (Val.reg "<vector>")'


def emit(line):
    return K.emit_insn(K.parse_one_insn(line))


class VectorOperationTest(unittest.TestCase):
    def test_lanewise_operations_have_no_result(self):
        for line in (
                "%r = add <2 x i32> %a, %b",
                "%r = udiv exact <4 x i8> %a, %b",
                "%r = trunc <2 x i64> %a to <2 x i32>",
                "%r = zext <4 x i8> %a to <4 x i32>",
                "%r = sext <2 x i16> %a to <2 x i64>",
                "%r = select <2 x i1> %c, <2 x i32> %a, <2 x i32> %b",
                "%r = select i1 %c, <2 x i8> %a, <2 x i8> %b",
                "%r = select i1 %c, <2 x ptr> %a, <2 x ptr> %b",
                "%r = select i1 %c, <vscale x 2 x i8> %a, <vscale x 2 x i8> %b",
                "%r = getelementptr i32, ptr %p, <2 x i64> %i",
                "%r = getelementptr i32, <2 x ptr> %p, i64 1"):
            with self.subTest(line=line):
                self.assertEqual(emit(line), f'{{ result := some "r", body := {NO_RESULT} }}')

    def test_scalar_operations_are_unchanged(self):
        for line, body in (
                ("%r = add i32 %a, %b", "Instr.binop"),
                ("%r = trunc i64 %a to i32", "Instr.trunc 64 32"),
                ("%r = select i1 %c, i32 %a, i32 %b", 'Instr.select (Val.reg "c") (Ty.i 32)'),
                ("%r = select i1 %c, ptr %a, ptr %b", 'Instr.select (Val.reg "c") Ty.ptr'),
                ("%r = select i1 %c, <{ i8, i32 }> %a, <{ i8, i32 }> %b", "Instr.select"),
                ("%r = getelementptr i32, ptr %p, i64 1", "Instr.gep")):
            with self.subTest(line=line):
                self.assertIn(body, emit(line))

    def test_replay_stops_at_a_vector_select(self):
        # The result is unused, so only the select itself can stop replay.
        cases = (("scalar_int", "i1", "i32", True),
                 ("scalar_ptr", "i1", "ptr", True),
                 ("scalar_arms", "i1", "<2 x i8>", False),
                 ("lanewise_arms", "<2 x i1>", "<2 x i8>", False))
        out = StringIO()
        out.write("import Solver.Llvm.Semantics\nopen Klean.Llvm\n")
        for name, cond, ty, runs in cases:
            text = (f"define i32 @{name}({cond} %c, {ty} %a, {ty} %b) {{\n"
                    f"  %r = select {cond} %c, {ty} %a, {ty} %b\n"
                    "  ret i32 7\n}\n")
            fn, = K.parse_ll(text)
            body = StringIO()
            K.emit_lean_fn(body, fn)
            out.write(body.getvalue().partition("\ndef asmSites_")[0] + "\n")
            call = f"runEntry fn_{name} 4 [1, 2, 3]"
            out.write(f"#guard {call} == some 7\n" if runs else f"#guard ({call}).isNone\n")
        with tempfile.TemporaryDirectory() as work:
            source = Path(work) / "VectorSelect.lean"
            source.write_text(out.getvalue())
            run = subprocess.run(["lake", "env", "lean", "-j1", str(source)], cwd=ROOT,
                                 capture_output=True, text=True)
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)


if __name__ == "__main__":
    unittest.main()
