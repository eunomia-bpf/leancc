"""`Instr.extram` detection must see the constructor, not identifier text.

A formal or operand named `%Instr.extram` lowers to `Val.reg "Instr.extram"`
in the emitted body. Substring gates on that text rejected such functions
even though no instruction was left unsupported.
"""

from io import StringIO
from pathlib import Path
import shutil
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "extractor" / "llvm"))
import extract as K


def emit(text):
    fn, = K.parse_ll(text)
    out = StringIO()
    K.emit_lean_fn(out, fn)
    return out.getvalue().partition("\ndef asmSites_")[0]


def template(name, param):
    return f"""define void @{name}(i1 %{param}) {{
entry:
  br i1 %{param}, label %a, label %b
a:
  ret void
b:
  ret void
}}
"""


# An unsupported instruction lowers to the constructor itself.
ATOMICRMW = """define i32 @a(ptr %p, i32 %v) {
entry:
  %r = atomicrmw add ptr %p, i32 %v seq_cst
  ret i32 %r
}
"""

# The constructor at the end of a longer identifier is not a use either.
LONGER = """define i1 @g(i1 %Instr.extram2) {
entry:
  br i1 %Instr.extram2, label %a, label %b
a:
  ret i1 true
b:
  ret i1 false
}
"""


class HasExtramTest(unittest.TestCase):
    def test_identifier_spelling_is_not_a_constructor(self):
        self.assertFalse(K.has_extram(emit(template("f", "Instr.extram"))))
        self.assertFalse(K.has_extram(emit(template("g", "c"))))
        self.assertFalse(K.has_extram(emit(LONGER)))

    def test_unsupported_instruction_is_a_constructor(self):
        self.assertTrue(K.has_extram(emit(ATOMICRMW)))

    @unittest.skipUnless(shutil.which("llvm-as"), "llvm-as not installed")
    def test_fixtures_are_valid_llvm(self):
        for text in (template("f", "Instr.extram"), template("g", "c"), ATOMICRMW, LONGER):
            run = subprocess.run(["llvm-as", "-o", "/dev/null"], input=text,
                                 capture_output=True, text=True)
            self.assertEqual(run.returncode, 0, run.stderr)

    def test_alpha_renamed_controls_emit_identical_bodies(self):
        named = emit(template("f", "Instr.extram"))
        plain = emit(template("g", "c"))
        self.assertEqual(
            named.replace('("Instr.extram"', '("c"').replace('"Instr.extram"', '"c"'),
            plain.replace("fn_g", "fn_f").replace('"g"', '"f"'))


if __name__ == "__main__":
    unittest.main()
