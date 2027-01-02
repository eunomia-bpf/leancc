#!/usr/bin/env python3
"""Tab whitespace in a load's pointer operand keeps the typed load.

`llvm-as` accepts any whitespace between `ptr` and its operand, so the
space and tab spellings of the same load must emit the same typed
instruction. A load the operand parser cannot read must fail explicitly
instead of inventing an 8-byte access at `undef`.
"""
from io import StringIO
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "extractor" / "llvm"))
import extract as K

MODULE = """target triple = "x86_64-unknown-linux-gnu"
@g = external global i32

define i32 @tab_load(i32 %x) {
entry:
  store i32 %x, ptr @g, align 4
  %v = load volatile i32,\tptr\t@g
  ret i32 %v
}

define i32 @unparsed_load(ptr %p) {
entry:
  %v = load i32, ptr
  ret i32 %v
}
"""

CHECK = """import Solver.Llvm.Semantics
open Klean.Llvm

def globals : Rt :=
  { mem := (Mem.empty.alloc 4).1, globalAddr := fun _ => ptrOf 1 0 }
"""


def emitted(name):
    fn = next((fn for fn in K.iter_functions(MODULE) if fn["name"] == name), None)
    assert fn is not None
    out = StringIO()
    K.emit_lean_fn(out, fn)
    return out.getvalue()


class LoadWhitespaceTest(unittest.TestCase):
    def test_operands_across_whitespace(self):
        # Space and tab spellings read the same type and address.
        self.assertEqual(K.memory_operands("load volatile i32,\tptr\t%p"),
                         ("i32", None, "%p"))
        self.assertEqual(K.memory_operands("load volatile i32, ptr %p"),
                         ("i32", None, "%p"))
        self.assertEqual(K.memory_operands("store i32 %v,\tptr\t%p"),
                         ("i32", "%v", "%p"))
        self.assertEqual(K.memory_operands("load i32,\tptr\t%p, align 4"),
                         ("i32", None, "%p"))
        # A bare `ptr` has no operand to read.
        self.assertIsNone(K.memory_operands("load i32, ptr"))

    def test_tab_load_emits_typed_load(self):
        self.assertIn("Instr.load (Ty.i 32) (Val.glob \"g\") 0",
                      emitted("tab_load"))

    def test_unparsed_load_fails_explicitly(self):
        body = emitted("unparsed_load")
        self.assertIn('Instr.extram "unparsed load"', body)
        self.assertNotIn("Instr.load", body)
        self.assertNotIn("Instr.load (Ty.i 64) Val.undef 0", body)

    def test_tab_load_replays(self):
        # The tab spelling stores then loads the same 4-byte cell, so the
        # replayed result is the argument; the unparsed load has no result.
        with tempfile.TemporaryDirectory() as tmp:
            source = Path(tmp) / "LoadWhitespace.lean"
            source.write_text(CHECK + emitted("tab_load").replace("List EnvSpec.Asm.Site", "List Unit")
                              + emitted("unparsed_load").replace("List EnvSpec.Asm.Site", "List Unit")
                              + "#guard (runEntryValue fn_tab_load 2 [5] globals)"
                                ".bind Scalar.concrete == some (5)\n"
                                "#guard (runEntryValue fn_unparsed_load 2 [0] globals)"
                                ".isNone\n")
            done = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true",
                                   str(source)], cwd=ROOT, text=True,
                                  capture_output=True)
            self.assertEqual(done.returncode, 0, done.stdout + done.stderr)


if __name__ == "__main__":
    unittest.main()
