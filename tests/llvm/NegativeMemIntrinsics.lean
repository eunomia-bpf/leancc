import Solver.Llvm.Private

/-! Negative soundness tests for the memory-intrinsic edges the other suites
do not pin together: `applyMem` destructures exactly four arguments, the
volatile flag must be a defined word, a zero length still requires a defined
destination (and a defined source for `memcpy`/`memmove`, though a
defined-but-unallocated source is harmless at length zero), the length is
masked to the overload width before any bound is checked, and a range
starting at a nonzero offset rejects when it straddles the end of its block
even though the same length fits at offset zero. Each rejection is paired
with the untampered call, which runs. -/

open Klean.Llvm

/-- Block 1 holds `1 2 3 4`; block 2 is four uninitialised bytes. -/
private def two : Option (Mem × Nat × Nat) := do
  let (m1, b1) := Mem.empty.alloc 4
  let (m2, b2) := m1.alloc 4
  let m3 ← m2.storeLE b1 0 4 0x04030201
  return (m3, b1, b2)

private def state (m : Mem) (b1 b2 : Nat) : Rt :=
  { mem := m
    regs := [("p", .word (ptrOf b1 0)), ("p1", .word (ptrOf b1 1)),
      ("q", .word (ptrOf b2 0)), ("q1", .word (ptrOf b2 1)),
      ("bad", .poison), ("far", .word 999)] }

private def run (i : Instr) : Option Rt := do
  let (m, b1, b2) ← two
  let t ← applyInstr (state m b1 b2) none i
  return t

private def ran (i : Instr) : Bool := (run i).isSome

private def after (i : Instr) (b : Nat) : Option (List (Option UInt8)) := do
  let t ← run i
  return (List.range 4).map (t.mem.readByte b)

private def set4 (dst value len vol : Val) : Instr :=
  .call ⟨.fn "llvm.memset.p0.i32", [dst, value, len, vol], none, false⟩

private def copy4 (dst src len vol : Val) : Instr :=
  .call ⟨.fn "llvm.memcpy.p0.p0.i32", [dst, src, len, vol], none, false⟩

private def move4 (dst src len vol : Val) : Instr :=
  .call ⟨.fn "llvm.memmove.p0.p0.i32", [dst, src, len, vol], none, false⟩

-- Arity: three or five arguments reject before any operand is read, while
-- the four-argument form of the same call runs.
#guard ran (.call ⟨.fn "llvm.memset.p0.i32",
  [(.reg "p"), (.int 8 65), (.int 32 2)], none, false⟩) = false
#guard ran (.call ⟨.fn "llvm.memset.p0.i32",
  [(.reg "p"), (.int 8 65), (.int 32 2), (.int 1 0), (.int 1 0)], none, false⟩) = false
#guard ran (.call ⟨.fn "llvm.memcpy.p0.p0.i32",
  [(.reg "q"), (.reg "p"), (.int 32 2)], none, false⟩) = false
#guard ran (set4 (.reg "p") (.int 8 65) (.int 32 2) (.int 1 0)) = true

-- The volatile flag must be a defined word: poison or an unbound register
-- rejects, while a concrete flag (either value) runs.
#guard ran (set4 (.reg "p") (.int 8 65) (.int 32 2) .poison) = false
#guard ran (set4 (.reg "p") (.int 8 65) (.int 32 2) (.reg "missing")) = false
#guard ran (set4 (.reg "p") (.int 8 65) (.int 32 2) (.int 1 1)) = true

-- A zero length accesses nothing, but the destination is still read first:
-- a poison destination rejects, while a defined-but-unallocated source
-- (word 999, no block) is harmless at length zero.
#guard ran (set4 (.reg "bad") (.int 8 65) (.int 32 0) (.int 1 0)) = false
#guard ran (copy4 (.reg "q") (.reg "far") (.int 32 0) (.int 1 0)) = true
#guard after (copy4 (.reg "q") (.reg "far") (.int 32 0) (.int 1 0)) 2 =
  some [none, none, none, none]
-- The source is read before the zero-length shortcut in `memcpy`, so a
-- poison source rejects even when nothing would be copied.
#guard ran (copy4 (.reg "q") .poison (.int 32 0) (.int 1 0)) = false
-- A poison fill byte is a value, not an address: at length zero it writes
-- nothing and runs, and at length one it poisons exactly that byte.
#guard ran (set4 (.reg "p") .poison (.int 32 0) (.int 1 0)) = true
#guard (match run (set4 (.reg "p") .poison (.int 32 1) (.int 1 0)) with
  | some t => t.mem.hasPoison 1 0 1 | none => false)

-- The length is masked to the overload width before the bound is checked:
-- `2^32 + 2` is length 2 under `i32` (writes two bytes) but length
-- `2^32 + 2` under `i64`, which overruns the four-byte block.
#guard after (.call ⟨.fn "llvm.memset.p0.i32",
    [(.reg "p"), (.int 8 65), (.int 32 (2 ^ 32 + 2)), (.int 1 0)], none, false⟩) 1 =
  some [some 65, some 65, some 3, some 4]
#guard ran (.call ⟨.fn "llvm.memset.p0.i64",
    [(.reg "p"), (.int 8 65), (.int 64 (2 ^ 32 + 2)), (.int 1 0)], none, false⟩) = false
-- `2^32 + 6` masks to 6 under `i32`, which still overruns the block.
#guard ran (.call ⟨.fn "llvm.memset.p0.i32",
    [(.reg "p"), (.int 8 65), (.int 32 (2 ^ 32 + 6)), (.int 1 0)], none, false⟩) = false

-- A range at a nonzero offset rejects when it straddles the block end,
-- even though the same length fits at offset zero: `fill` and `copy`
-- check `ofs + n ≤ block length` on both ends.
#guard ran (set4 (.reg "p1") (.int 8 65) (.int 32 4) (.int 1 0)) = false
#guard ran (set4 (.reg "p1") (.int 8 65) (.int 32 3) (.int 1 0)) = true
#guard ran (copy4 (.reg "q1") (.reg "p") (.int 32 4) (.int 1 0)) = false
#guard ran (copy4 (.reg "q") (.reg "q1") (.int 32 4) (.int 1 0)) = false
#guard ran (copy4 (.reg "q1") (.reg "p") (.int 32 3) (.int 1 0)) = true

-- `memcpy` ranges in one block must be equal or disjoint: a two-byte copy
-- from offset 0 to offset 1 overlaps, and so does the reverse, while a
-- one-byte copy onto the adjacent offset is disjoint and runs. `memmove`
-- has no such guard and copies the original bytes.
#guard ran (copy4 (.reg "p1") (.reg "p") (.int 32 2) (.int 1 0)) = false
#guard ran (copy4 (.reg "p") (.reg "p1") (.int 32 2) (.int 1 0)) = false
#guard ran (copy4 (.reg "p") (.reg "p1") (.int 32 1) (.int 1 0)) = true
#guard after (move4 (.reg "p1") (.reg "p") (.int 32 2) (.int 1 0)) 1 =
  some [some 1, some 1, some 2, some 4]

-- The `inline` overloads share the byte semantics and the same rejection
-- discipline: `llvm.memset.inline.p0.i32` fills and
-- `llvm.memcpy.inline.p0.p0.i64` copies, but a poison volatile flag or an
-- overrunning length rejects exactly as in the plain form.
#guard after (.call ⟨.fn "llvm.memset.inline.p0.i32",
    [(.reg "p"), (.int 8 65), (.int 32 2), (.int 1 0)], none, false⟩) 1 =
  some [some 65, some 65, some 3, some 4]
#guard ran (.call ⟨.fn "llvm.memset.inline.p0.i32",
    [(.reg "p"), (.int 8 65), (.int 32 2), .poison], none, false⟩) = false
#guard ran (.call ⟨.fn "llvm.memset.inline.p0.i32",
    [(.reg "p"), (.int 8 65), (.int 32 6), (.int 1 0)], none, false⟩) = false
#guard after (.call ⟨.fn "llvm.memcpy.inline.p0.p0.i64",
    [(.reg "q"), (.reg "p"), (.int 64 2), (.int 1 0)], none, false⟩) 2 =
  some [some 1, some 2, none, none]
#guard ran (.call ⟨.fn "llvm.memcpy.inline.p0.p0.i64",
    [(.reg "q"), (.reg "p"), (.int 64 2), .poison], none, false⟩) = false
-- A poison fill poisons exactly the bytes it writes: writing one byte of
-- `65` and one poison byte over a clean block leaves the other two clean,
-- and a later load of the poison byte alone reads poison.
#guard after (set4 (.reg "p") (.int 8 65) (.int 32 1) (.int 1 0)) 1 =
  some [some 65, some 2, some 3, some 4]
#guard after (set4 (.reg "p1") .poison (.int 32 1) (.int 1 0)) 1 =
  some [some 1, some 0, some 3, some 4]
#guard (match run (set4 (.reg "p1") .poison (.int 32 1) (.int 1 0)) with
  | some t => t.mem.hasPoison 1 1 1 && !t.mem.hasPoison 1 0 1 &&
      !t.mem.hasPoison 1 2 1 && !t.mem.hasPoison 1 3 1
  | none => false)
#guard (match run (set4 (.reg "p1") .poison (.int 32 1) (.int 1 0)) with
  | some t => t.mem.readByte 1 0 == some 1 && t.mem.readByte 1 2 == some 3
  | none => false)

-- Literal operands must have the overload's types: a length of another width,
-- a non-`i1` volatile flag, a non-`i8` fill value and an integer in a pointer
-- slot reject, also at length zero.
#guard ran (set4 (.reg "p") (.int 8 65) (.int 64 2) (.int 1 0)) = false
#guard ran (set4 (.reg "p") (.int 8 65) (.int 32 2) (.int 8 0)) = false
#guard ran (set4 (.reg "p") (.int 32 65) (.int 32 2) (.int 1 0)) = false
#guard ran (set4 (.int 64 0) (.int 8 65) (.int 32 0) (.int 1 0)) = false
#guard ran (copy4 (.reg "q") (.int 64 0) (.int 32 0) (.int 1 0)) = false
#guard ran (move4 (.reg "q") (.reg "p") (.int 64 2) (.int 1 0)) = false
#guard ran (copy4 (.reg "q") (.reg "p") (.int 32 2) (.int 1 0)) = true
