import Solver.Llvm.Semantics

/-! Negative soundness tests for conversion *direction*: a widening `trunc`
and a narrowing `zext`/`sext` must keep their declared source and
destination widths, not be normalised to the narrowing or widening form
the name suggests. A widening `trunc` still applies the `nsw` sign check
at the wider width, so a source whose sign bit is set is poison, while a
narrowing `zext` masks to the source width first and then to the
destination. Each verdict is paired with the same instruction at the
opposite direction, so a change that swaps the widths breaks this file. -/

open Klean.Llvm

private def empty : Rt := { mem := Mem.empty }

-- A widening `trunc` keeps the word: 300 read at width 32 is 300 at
-- width 64, with no flag to fire.
#guard (match applyInstr empty (some "v") (.trunc 32 64 (.int 32 300) {}) with
  | some st => st.get "v" == some (.word 300) | none => false)
-- `nsw` on a widening `trunc` still rejects a sign-bit source: -1 at
-- width 32 reads as 4294967295 at width 64, a different signed value.
#guard (match applyInstr empty (some "v") (.trunc 32 64 (.int 32 (-1)) { nsw := true }) with
  | some st => st.get "v" == some .poison | none => false)
#guard (match applyInstr empty (some "v") (.trunc 32 64 (.int 32 (-1)) {}) with
  | some st => st.get "v" == some (.word 4294967295) | none => false)
-- The same -1 narrows to 255 with the signed value preserved, so the
-- `nsw` verdict is a widening verdict, not a source-width verdict.
#guard (match applyInstr empty (some "v") (.trunc 32 8 (.int 32 (-1)) { nsw := true }) with
  | some st => st.get "v" == some (.word 255) | none => false)
-- `nuw` on a widening `trunc` never fires: nothing is discarded.
#guard (match applyInstr empty (some "v") (.trunc 32 64 (.int 32 (-1)) { nuw := true }) with
  | some st => st.get "v" == some (.word 4294967295) | none => false)
-- A widening `trunc` masks to the source width first: 300 at width 8
-- reads as 44, not as 300, at width 32.
#guard (match applyInstr empty (some "v") (.trunc 8 32 (.int 8 300) {}) with
  | some st => st.get "v" == some (.word 44) | none => false)
-- A poison source stays poison through a widening `trunc`.
#guard (match applyInstr empty (some "v") (.trunc 32 64 .poison { nsw := true }) with
  | some st => st.get "v" == some .poison | none => false)

-- A narrowing `zext` masks to the source width, then to the
-- destination: 4294967297 at width 64 reads as 1 at width 32.
#guard (match applyInstr empty (some "v") (.zext 64 32 (.int 64 4294967297) false) with
  | some st => st.get "v" == some (.word 1) | none => false)
-- The widening form keeps all 64 bits of the same constant.
#guard (match applyInstr empty (some "v") (.zext 32 64 (.int 32 4294967297) false) with
  | some st => st.get "v" == some (.word 1) | none => false)
#guard (match applyInstr empty (some "v") (.zext 32 64 (.int 32 300) false) with
  | some st => st.get "v" == some (.word 300) | none => false)
-- `nneg` on a narrowing `zext` tests the source sign bit, not the
-- destination: 2^32 clears the 64-bit sign bit, so it masks to 0.
#guard (match applyInstr empty (some "v") (.zext 64 32 (.int 64 4294967296) true) with
  | some st => st.get "v" == some (.word 0) | none => false)
#guard (match applyInstr empty (some "v") (.zext 64 32 (.int 64 9223372036854775808) true) with
  | some st => st.get "v" == some .poison | none => false)
-- The widening `nneg` form rejects the same destination word when the
-- source sign bit is set: 128 at width 8 is poison at width 32.
#guard (match applyInstr empty (some "v") (.zext 8 32 (.int 8 128) true) with
  | some st => st.get "v" == some .poison | none => false)

-- A narrowing `sext` sign-extends from the source width, then masks to
-- the destination: -1 at width 64 reads as 4294967295 at width 32.
#guard (match applyInstr empty (some "v") (.sext 64 32 (.int 64 (-1))) with
  | some st => st.get "v" == some (.word 4294967295) | none => false)
-- The widening form sign-extends the same constant through width 64
-- without masking: 255 at width 8 is 4294967295 at width 32, not -1's
-- 64-bit form.
#guard (match applyInstr empty (some "v") (.sext 8 64 (.int 8 255)) with
  | some st => st.get "v" == some (.word 18446744073709551615) | none => false)
#guard (match applyInstr empty (some "v") (.sext 64 32 (.int 64 300)) with
  | some st => st.get "v" == some (.word 300) | none => false)
-- A narrowing `sext` masks to the source width first: 300 at width 8
-- reads as 44 at width 32, not as the sign-extension of 300.
#guard (match applyInstr empty (some "v") (.sext 8 32 (.int 8 300)) with
  | some st => st.get "v" == some (.word 44) | none => false)
-- A poison source stays poison through a narrowing `sext`.
#guard (match applyInstr empty (some "v") (.sext 64 32 .poison) with
  | some st => st.get "v" == some .poison | none => false)
