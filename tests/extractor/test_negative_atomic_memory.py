"""Negative soundness tests for ordered (atomic/volatile) memory access.

The scalar model has no ordering or coherence semantics, so an
`atomic`/`volatile` `load`/`store` must never be silently lowered to a
plain `Instr.load`/`Instr.store` that a checker could accept as an
unordered access: any such access carries an ordering suffix and must
degrade to `Instr.extram`, exactly like `atomicrmw`/`cmpxchg`/`fence`.
Plain (unordered) neighbours keep their real instructions, so a refusal
is attributable to the ordering qualifier, not to the access shape.
"""

from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "extractor" / "llvm"))
import extract as K


def emit(line):
    return K.emit_insn(K.parse_one_insn(line))


class NegativeAtomicMemory(unittest.TestCase):
    def test_atomic_loads_are_extram_not_plain_loads(self):
        # An atomic load with any ordering, with or without a syncscope,
        # must not become a plain load that drops the ordering claim.
        for line in ("%r = load atomic i32, ptr %p, align 4 monotonic",
                     "%r = load atomic i32, ptr %p, align 4 acquire",
                     "%r = load atomic i32, ptr %p, align 4 seq_cst",
                     '%r = load atomic i32, ptr %p, align 4 seq_cst, syncscope "device"',
                     "%r = load atomic volatile i32, ptr %p, align 4 acquire"):
            with self.subTest(line=line):
                self.assertIn("Instr.extram", emit(line))
                self.assertNotIn("Instr.load", emit(line))

    def test_atomic_stores_are_extram_not_plain_stores(self):
        # An atomic store with a release/seq_cst ordering (or a
        # syncscope) must not become a plain store.
        for line in ("store atomic i32 1, ptr %p, align 4 monotonic",
                     "store atomic i32 1, ptr %p, align 4 release",
                     "store atomic i32 1, ptr %p, align 4 seq_cst",
                     'store atomic i32 1, ptr %p, align 4 seq_cst, syncscope "device"',
                     "store atomic volatile i32 1, ptr %p, align 4 release"):
            with self.subTest(line=line):
                self.assertIn("Instr.extram", emit(line))
                self.assertNotIn("Instr.store", emit(line))

    def test_volatile_accesses_are_extram_not_plain_accesses(self):
        # A volatile access may be observed by hardware; modelling it as
        # an ordinary load/store would lose that, so it degrades too.
        for line in ("%r = load volatile i32, ptr %p, align 4",
                     "store volatile i32 1, ptr %p, align 4"):
            with self.subTest(line=line):
                self.assertIn("Instr.extram", emit(line))
                self.assertNotIn("Instr.load", emit(line))
                self.assertNotIn("Instr.store", emit(line))

    def test_untampered_plain_accesses_still_emit(self):
        # The ordering qualifier is what is refused: plain loads and
        # stores next to ordered ones keep their real forms.
        self.assertIn("Instr.load (Ty.i 32)", emit("%r = load i32, ptr %p, align 4"))
        self.assertIn("Instr.store (Ty.i 32)", emit("store i32 1, ptr %p, align 4"))


if __name__ == "__main__":
    unittest.main()
