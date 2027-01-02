"""Negative soundness tests for `forward.local_cycles`: the Lean
`checkCycles` checker accepts an equal-level cycle only out of an
internal body, and the search must refuse to propose levels at all
when a cyclic component can make an external call or an `asm` call.
The pre-existing `test_cycle_locality` pins a plain call moved into
the cycle; the cases here pin the sharp boundaries the Lean side now
covers in `tests/llvm/NegativeCheckCycles.lean`: a call moved to a
non-cyclic block, a fence lowered to `extram`, an `asm` call, and a
scalar intrinsic inside the cycle (which stays internal)."""

import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "solver/flow"))
import forward
from summary import extract


def function(body):
    fn, = extract.iter_functions(f"""
target datalayout = "e-p:64:64-i64:64"
define void @run(ptr %p, i64 %n, i1 %cond) {{
entry:
{body}
}}
""")
    return fn


# A cycle `head -> fork -> left/right -> join -> head` with an exit
# edge; every block is internal unless the case under test adds a
# non-local instruction.
CYCLE = """
  br label %head
head:
  %i = phi i8 [ 7, %entry ], [ %next, %join ]
  %more = icmp ne i8 %i, 0
  br i1 %more, label %fork, label %exit
fork:
  br i1 %cond, label %left, label %right
left:
  br label %join
right:
  br label %join
join:
  %next = sub i8 %i, 1
  br label %head
exit:
  ret void"""


class NegativeLocalCycles(unittest.TestCase):
    def test_plain_cycle_proposes_levels(self):
        levels = forward.local_cycles(function(CYCLE))
        self.assertIsNotNone(levels)
        # Every block gets exactly one level, in component order.
        self.assertEqual({label for label, _ in levels},
                         {"entry", "head", "fork", "left", "right", "join", "exit"})

    def test_external_call_in_cyclic_block_refuses(self):
        inside = function(CYCLE.replace("left:", "left:\n  call void @visit()"))
        self.assertIsNone(forward.local_cycles(inside))

    def test_external_call_outside_cycle_still_proposes(self):
        # A call in the entry block is not in a cyclic component, so
        # the levels remain valid for the cycle itself.
        outside = function("  call void @visit()\n" + CYCLE)
        self.assertIsNotNone(forward.local_cycles(outside))

    def test_fence_in_cyclic_block_refuses(self):
        # A fence lowers to `extram`, which is not an internal body;
        # the Lean `internalBody` check rejects the same-level edge.
        fenced = function(CYCLE.replace("left:", "left:\n  fence seq_cst"))
        self.assertIsNone(forward.local_cycles(fenced))
        # The untampered `left` with no fence proposes levels.
        self.assertIsNotNone(forward.local_cycles(function(CYCLE)))

    def test_asm_call_in_cyclic_block_refuses(self):
        asm = function(CYCLE.replace(
            "left:", 'left:\n  call void asm sideeffect "mfence", "~{memory}"()'))
        self.assertIsNone(forward.local_cycles(asm))

    def test_scalar_intrinsic_in_cyclic_block_stays_internal(self):
        intrinsic = function(CYCLE.replace(
            "left:", "left:\n  %b = call i32 @llvm.abs.i32(i32 1)"))
        self.assertIsNotNone(forward.local_cycles(intrinsic))

    def test_callbr_in_cyclic_block_refuses(self):
        # `callbr` is not a local terminator on the Lean side, so the
        # search must not propose levels for a cycle containing one.
        callbr = function(CYCLE.replace(
            "left:\n  br label %join",
            'left:\n  %r = callbr i32(i32) asm "x", "=r,~{dirflags},~{fpsr},~{memory}"(i32 1)'
            ' to label %join [ label %join ]'))
        self.assertIsNone(forward.local_cycles(callbr))


if __name__ == "__main__":
    unittest.main()
