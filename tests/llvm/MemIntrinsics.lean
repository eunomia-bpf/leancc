import Solver.Llvm.Private

open Klean.Llvm

/-! Byte semantics of `llvm.memset`, `llvm.memcpy` and `llvm.memmove`. -/

/-- Block 1 holds `1 2 3 4`, followed by two bytes that were never written.
Block 2 is four uninitialised bytes. -/
private def mem : Option Mem :=
  ((Mem.empty.alloc 6).1.alloc 4).1.storeLE 1 0 4 0x04030201

private def state (m : Mem) (len : Scalar := .word 2) : Rt :=
  { mem := m
    regs := [("a", .word (ptrOf 1 0)), ("a1", .word (ptrOf 1 1)), ("b", .word (ptrOf 2 0)),
      ("bad", .poison), ("n", len)] }

private def call (name : String) (dst src len : Val) : Instr :=
  .call ⟨.fn name, [dst, src, len, .int 1 0], none, false⟩

private def set (dst value len : Val) := call "llvm.memset.p0.i64" dst value len
private def copy (dst src len : Val) := call "llvm.memcpy.p0.p0.i64" dst src len
private def move (dst src len : Val) := call "llvm.memmove.p0.p0.i64" dst src len

/-- The chosen bytes of one block after the instruction; `none` is a byte that
is uninitialised. The outer `none` means the instruction has no result. -/
private def after (i : Instr) (b : Nat) (len : Scalar := .word 2) :
    Option (List (Option UInt8)) := do
  let t ← applyInstr (state (← mem) len) none i
  return (List.range 4).map (t.mem.readByte b)

private def ran (i : Instr) (len : Scalar := .word 2) : Bool := (after i 1 len).isSome

private def n (k : Int) : Val := .int 64 k

example : after (set (.reg "a1") (.int 8 9) (n 2)) 1 = some [some 1, some 9, some 9, some 4] := rfl
example : after (set (.reg "a") (.int 8 (-1)) (.reg "n")) 1 =
    some [some 255, some 255, some 3, some 4] := rfl
example : after (copy (.reg "b") (.reg "a") (n 4)) 2 = some [some 1, some 2, some 3, some 4] := rfl
-- Bytes that were never written stay unwritten in the destination.
example : (do
    let t ← applyInstr (state (← mem)) none (copy (.reg "a") (.reg "b") (n 2))
    return (List.range 4).map (t.mem.readByte 1)) = some [none, none, some 3, some 4] := rfl

-- Overlap: `memmove` copies the original bytes, `memcpy` has no result.
example : after (move (.reg "a1") (.reg "a") (n 3)) 1 = some [some 1, some 1, some 2, some 3] := rfl
example : after (move (.reg "a") (.reg "a1") (n 3)) 1 = some [some 2, some 3, some 4, some 4] := rfl
example : ran (copy (.reg "a1") (.reg "a") (n 3)) = false := rfl
example : after (copy (.reg "a") (.reg "a") (n 4)) 1 = some [some 1, some 2, some 3, some 4] := rfl

-- The whole range must lie in one block.
example : ran (set (.reg "a") (.int 8 0) (n 6)) = true := rfl
example : ran (set (.reg "a") (.int 8 0) (n 7)) = false := rfl
example : ran (set (.reg "a") (.int 8 0) (n (-1))) = false := rfl
example : ran (copy (.reg "a") (.reg "b") (n 5)) = false := rfl
example : ran (set .null (.int 8 0) (n 1)) = false := rfl

-- A zero length accesses nothing. Pointers and length must still be defined.
example : after (set .null (.int 8 0) (n 0)) 1 = some [some 1, some 2, some 3, some 4] := rfl
example : ran (set (.reg "bad") (.int 8 0) (n 0)) = false := rfl
example : ran (copy (.reg "a") (.reg "bad") (n 1)) = false := rfl
example : ran (set (.reg "a") (.int 8 0) (.reg "n")) .poison = false := rfl

-- A poisoned fill value poisons exactly the written bytes.
example : (do
    let t ← applyInstr (state (← mem)) none (set (.reg "a1") .poison (n 2))
    return (List.range 4).map fun i => t.mem.hasPoison 1 i 1) =
      some [false, true, true, false] := rfl

-- The `i32` length and `inline` forms share the semantics.
example : after (call "llvm.memset.p0.i32" (.reg "a") (.int 8 7) (.int 32 1)) 1 =
    some [some 7, some 2, some 3, some 4] := rfl
example : after (call "llvm.memcpy.inline.p0.p0.i64" (.reg "b") (.reg "a") (n 1)) 2 =
    some [some 1, none, none, none] := rfl

-- The length is read at the overload width, for a register as for a
-- literal: `2^32 + 2` fills two bytes of an `i32` memset, and a word
-- masked to zero accesses nothing.
example : after (call "llvm.memset.p0.i32" (.reg "a") (.int 8 9) (.reg "n")) 1
    (.word (2 ^ 32 + 2)) = some [some 9, some 9, some 3, some 4] := rfl
example : after (call "llvm.memset.p0.i32" (.reg "a") (.int 8 9) (.reg "n")) 1
    (.word (2 ^ 32)) = some [some 1, some 2, some 3, some 4] := rfl
-- An `i64` length keeps the same raw word, so it still rejects on a
-- four-byte block.
example : ran (call "llvm.memset.p0.i64" (.reg "a") (.int 8 9) (.reg "n"))
    (.word (2 ^ 32 + 2)) = false := rfl
-- A poison length has no defined word at either width.
example : ran (call "llvm.memset.p0.i32" (.reg "a") (.int 8 9) (.reg "n")) .poison = false := rfl

-- An `i32` length reached through a typed entry agrees with the literal:
-- a raw argument of `2^32 + 2` fills two bytes.
private def fill2Block : Block :=
  { label := "entry",
    body := [Stmt.mk none (.call
      { callee := .fn "llvm.memset.p0.i32",
        args := [(.reg "p"), (.int 8 9), (.reg "n"), (.int 1 0)], ret := none })],
    term := .ret none }

private def fill2 : Fn :=
  { name := "fill2"
    params := [("p", .ptr), ("n", .i 32)]
    ret := .void
    blocks := [fill2Block] }

private def fillStart (m : Mem) : Option (List (Option UInt8)) := do
  let st := entryState fill2 [ptrOf 1 0, 2 ^ 32 + 2] { mem := m }
  let t ← applyInstr st none (.call
    { callee := .fn "llvm.memset.p0.i32",
      args := [(.reg "p"), (.int 8 9), (.reg "n"), (.int 1 0)], ret := none })
  return (List.range 4).map (t.mem.readByte 1)

example : (do let m ← mem; fillStart m) = some [some 9, some 9, some 3, some 4] := rfl

-- `memcpy.inline` may not overlap, where ordinary `memcpy` accepts the
-- equal-range case: equal ranges, and a partial overlap in either order.
example : ran (call "llvm.memcpy.inline.p0.p0.i64" (.reg "a") (.reg "a") (n 4)) = false := rfl
example : ran (call "llvm.memcpy.inline.p0.p0.i64" (.reg "a1") (.reg "a") (n 3)) = false := rfl
example : ran (call "llvm.memcpy.inline.p0.p0.i64" (.reg "a") (.reg "a1") (n 3)) = false := rfl
-- Disjoint inline ranges in either order copy exactly.
example : after (call "llvm.memcpy.inline.p0.p0.i64" (.reg "a") (.reg "b") (n 2)) 1 =
    some [none, none, some 3, some 4] := rfl
example : after (call "llvm.memcpy.inline.p0.p0.i64" (.reg "b") (.reg "a") (n 4)) 2 =
    some [some 1, some 2, some 3, some 4] := rfl
-- An inline zero-length copy still accesses nothing.
example : after (call "llvm.memcpy.inline.p0.p0.i64" (.reg "a") (.reg "a") (n 0)) 1 =
    some [some 1, some 2, some 3, some 4] := rfl

-- Other address spaces, atomic variants and unknown names are not no-ops.
example : ran (call "llvm.memset.p256.i64" (.reg "a") (.int 8 0) (n 1)) = false := rfl
example : ran (call "llvm.memcpy.element.unordered.atomic.p0.p0.i64"
    (.reg "b") (.reg "a") (n 4)) = false := rfl
-- A memory intrinsic cannot produce a value.
example : ran (.call ⟨.fn "llvm.memset.p0.i64", [.reg "a", .int 8 0, n 1, .int 1 0],
    some (.i 64), false⟩) = false := rfl
