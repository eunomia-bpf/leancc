import Solver.Llvm.Semantics

/-! Negative soundness tests for conversions fed by registers and
arguments, whose stored words are held unmasked. The literal and
unbound cases are pinned elsewhere, but a register holding a word
wider than the declared source width must still be masked to that
width before `sext`, `zext` (including the `nneg` promise) and
`trunc` read its sign or drop its high bits: a stored `256` is `0`
at width 8, a stored `255` sign-extends as `-1`, and an `nneg`
promise on a stored `256` is about the masked `0`, not the stored
sign bit. Each rejection is paired with the same register holding
the masked value, so a change that reads the stored word directly
breaks this file. -/

open Klean.Llvm

private def empty : Rt := { mem := Mem.empty }

private def regState (x : Nat) : Rt :=
  { empty with regs := [("x", .word x)] }

-- A register holding 256 masks to 0 at width 8 before `sext` reads
-- its sign bit: the extension is 0, not the sign-extension of the
-- stored word (which would be all ones).
#guard (match applyInstr (regState 256) (some "v") (.sext 8 32 (.reg "x")) with
  | some st => st.get "v" == some (.word 0) | none => false)
-- The same register holding 128 keeps its sign bit at width 8 and
-- sign-extends as -128: the verdict is the masked word, not the
-- stored one.
#guard (match applyInstr (regState 128) (some "v") (.sext 8 32 (.reg "x")) with
  | some st => st.get "v" == some (.word (2 ^ 32 - 128)) | none => false)
#guard (match applyInstr (regState 255) (some "v") (.sext 8 32 (.reg "x")) with
  | some st => st.get "v" == some (.word (2 ^ 32 - 1)) | none => false)
-- A stored 300 masks to 44 at width 8, a non-negative word, so the
-- extension keeps 44 rather than sign-extending 300's low byte
-- unmasked.
#guard (match applyInstr (regState 300) (some "v") (.sext 8 32 (.reg "x")) with
  | some st => st.get "v" == some (.word 44) | none => false)

-- `zext` masks the register first too: 256 reads as 0, 300 as 44.
#guard (match applyInstr (regState 256) (some "v") (.zext 8 32 (.reg "x") false) with
  | some st => st.get "v" == some (.word 0) | none => false)
#guard (match applyInstr (regState 300) (some "v") (.zext 8 32 (.reg "x") false) with
  | some st => st.get "v" == some (.word 44) | none => false)
-- The `nneg` promise tests the masked word: a stored 256 masks to 0,
-- below the width-8 sign threshold, so it passes, while a stored 128
-- keeps its sign bit and poisons.
#guard (match applyInstr (regState 256) (some "v") (.zext 8 32 (.reg "x") true) with
  | some st => st.get "v" == some (.word 0) | none => false)
#guard (match applyInstr (regState 128) (some "v") (.zext 8 32 (.reg "x") true) with
  | some st => st.get "v" == some .poison | none => false)
-- A register bound to poison stays poison through either extension,
-- never a masked word.
#guard (match applyInstr { empty with regs := [("x", .poison)] } (some "v")
    (.sext 8 32 (.reg "x")) with
  | some st => st.get "v" == some .poison | none => false)
#guard (match applyInstr { empty with regs := [("x", .poison)] } (some "v")
    (.zext 8 32 (.reg "x") true) with
  | some st => st.get "v" == some .poison | none => false)

-- `trunc` masks a register to its source width before the flag
-- tests: a stored 256 is 0 at width 8, so `nuw` does not fire, and a
-- stored 300 is 44, below the `nsw` threshold of its own width.
#guard (match applyInstr (regState 256) (some "v")
    (.trunc 8 32 (.reg "x") { nuw := true }) with
  | some st => st.get "v" == some (.word 0) | none => false)
#guard (match applyInstr (regState 300) (some "v")
    (.trunc 8 32 (.reg "x") { nsw := true }) with
  | some st => st.get "v" == some (.word 44) | none => false)
-- The same narrowing verdicts fire on the masked word, not the stored
-- one: a stored 255 masks to 255 at width 8, so a narrowing `nsw`
-- truncation to width 1 poisons (signed 255 is -1, low bit 1 is -1
-- at width 1, so the sign is preserved, but `nuw` fires on the
-- discarded bits), and a flag-free truncation keeps the low bit.
#guard (match applyInstr (regState 255) (some "v")
    (.trunc 8 1 (.reg "x") { nuw := true }) with
  | some st => st.get "v" == some .poison | none => false)
#guard (match applyInstr (regState 255) (some "v")
    (.trunc 8 1 (.reg "x") {}) with
  | some st => st.get "v" == some (.word 1) | none => false)

-- An argument is masked to the declared width the same way: 256
-- reads as 0 at width 8 for `sext`, and 128 as -1.
#guard (match applyInstr { empty with args := [256] } (some "v")
    (.sext 8 32 (.arg 0)) with
  | some st => st.get "v" == some (.word 0) | none => false)
#guard (match applyInstr { empty with args := [128] } (some "v")
    (.sext 8 32 (.arg 0)) with
  | some st => st.get "v" == some (.word (2 ^ 32 - 128)) | none => false)
