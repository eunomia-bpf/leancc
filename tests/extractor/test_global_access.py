#!/usr/bin/env python3
"""Direct loads and stores of globals keep their operands."""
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
@g = external global i64

define i64 @roundtrip(i64 %x) {
entry:
  store i64 %x, ptr @g, align 8
  %r = load i64, ptr @g, align 8
  ret i64 %r
}

define i64 @volatile_constant(i64 %x) {
entry:
  store atomic volatile i64 7, ptr @g monotonic, align 8
  store volatile i64 9, ptr @g, align 8
  %r = load atomic volatile i64, ptr @g monotonic, align 8
  ret i64 %r
}

define i64 @ordered_load(i64 %x) {
entry:
  store i64 %x, ptr @g, align 8
  %r = load atomic i64, ptr @g syncscope("singlethread") acquire, align 8
  ret i64 %r
}

define i64 @global_value(i64 %x) {
entry:
  store ptr @g, ptr @g, align 8
  %r = load i64, ptr @g, align 8
  ret i64 %r
}

define i64 @expression_address(i64 %x) {
entry:
  store i64 %x, ptr getelementptr inbounds (i8, ptr @g, i64 0), align 8
  ret i64 %x
}

define i64 @expression_value(i64 %x) {
entry:
  store i64 ptrtoint (ptr @g to i64), ptr @g, align 8
  ret i64 %x
}

define i64 @float_value(i64 %x) {
entry:
  store double 1.000000e+00, ptr @g, align 8
  ret i64 %x
}
"""

# Block 1 holds @g.
CHECK = """import Solver.Llvm.Semantics
open Klean.Llvm

def globals : Rt :=
  { mem := (Mem.empty.alloc 8).1, globalAddr := fun _ => ptrOf 1 0 }
"""


def result(name, value):
    run = f"(runEntryValue fn_{name} 2 [5] globals)"
    return (f"#guard {run}.isNone\n" if value is None else
            f"#guard {run}.bind Scalar.concrete == some ({value})\n")


# Ordered (atomic/volatile) accesses are not replayed: they degrade to
# `extram`, so neither the atomic-store function nor the ordered-load
# function has a result.
EXPECT = (result("roundtrip", 5) + result("volatile_constant", None)
          + result("ordered_load", None) + result("global_value", None)
          + result("expression_address", None) + result("expression_value", None)
          + result("float_value", None))


class GlobalAccessTest(unittest.TestCase):
    def test_operands(self):
        # Ordered accesses are unread: no plain operands, so the emitter
        # degrades them to `extram` instead of a load or store.
        self.assertIsNone(K.memory_operands("store volatile i64 %x, ptr @g, align 8"))
        self.assertIsNone(K.memory_operands("load atomic i64, ptr @g acquire, align 8"))
        self.assertIsNone(K.memory_operands("store atomic i64 %x, ptr @g release, align 8"))
        self.assertEqual(K.memory_operands("store i64 %x, ptr @g, align 8"),
                         ("i64", "%x", "@g"))
        self.assertEqual(K.memory_operands("load i64, ptr @g, align 8"),
                         ("i64", None, "@g"))
        address = K.memory_operands("load i64, ptr addrspace(256) @g, align 8")[2]
        self.assertEqual(K.lean_val(address), K.UNSUPPORTED)

    def test_replay(self):
        out = StringIO()
        for fn in K.iter_functions(MODULE):
            K.emit_lean_fn(out, fn)
        with tempfile.TemporaryDirectory() as tmp:
            source = Path(tmp) / "GlobalAccess.lean"
            source.write_text(CHECK + out.getvalue().replace("List EnvSpec.Asm.Site", "List Unit")
                              + EXPECT)
            done = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", str(source)],
                                  cwd=ROOT, text=True, capture_output=True)
            self.assertEqual(done.returncode, 0, done.stdout + done.stderr)


if __name__ == "__main__":
    unittest.main()
