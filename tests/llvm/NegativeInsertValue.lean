import Solver.Llvm.Semantics

/-! Negative soundness tests for `insertvalue` field writes the other
negative suites do not pin: writing field 1 keeps field 0, an in-place
write (`none` result) updates the source pair itself, a `poison` insert
value poisons only the written field, an `undef` insert reads as word 0,
and a non-register source havocs instead of reporting a pair. The
untampered write into field 0 is pinned alongside, so a kept sibling
field is attributable to the write, not to a refusal to insert. -/

open Klean.Llvm

private def empty : Rt := { mem := Mem.empty }

-- `200 + 100` wraps to 44 with overflow flag 1, so the pair is `(44, 1)`.
private def withPair (r : Rt) : Option Rt :=
  applyInstr r (some "p") (.checked .add false 8 (.int 64 200) (.int 64 100))

-- Writing field 1 keeps field 0, and the written value is masked at
-- width 64: an `i8` literal of 300 lands as word 300, not 44.
#guard (match withPair empty with
  | some st => match applyInstr st (some "u") (.insertvalue (.reg "p") (.int 8 300) 1) with
      | some st' => match applyInstr st' (some "a") (.extractvalue (.reg "u") 1) with
          | some st'' => st''.get "a" == some (.word 300) | none => false
      | none => false
  | none => false)
#guard (match withPair empty with
  | some st => match applyInstr st (some "u") (.insertvalue (.reg "p") (.int 64 7) 1) with
      | some st' => match applyInstr st' (some "a") (.extractvalue (.reg "u") 0) with
          | some st'' => st''.get "a" == some (.word 44) | none => false
      | none => false
  | none => false)
-- Writing field 0 keeps field 1.
#guard (match withPair empty with
  | some st => match applyInstr st (some "u") (.insertvalue (.reg "p") (.int 64 42) 0) with
      | some st' => match applyInstr st' (some "a") (.extractvalue (.reg "u") 1) with
          | some st'' => st''.get "a" == some (.word 1) | none => false
      | none => false
  | none => false)
-- An in-place write (no result name) updates the source pair itself:
-- reading field 1 from `"p"` afterwards reports the inserted word.
#guard (match withPair empty with
  | some st => match applyInstr st none (.insertvalue (.reg "p") (.int 64 7) 1) with
      | some st' => match applyInstr st' (some "a") (.extractvalue (.reg "p") 1) with
          | some st'' => st''.get "a" == some (.word 7) | none => false
      | none => false
  | none => false)
#guard (match withPair empty with
  | some st => match applyInstr st none (.insertvalue (.reg "p") (.int 64 7) 1) with
      | some st' => match applyInstr st' (some "a") (.extractvalue (.reg "p") 0) with
          | some st'' => st''.get "a" == some (.word 44) | none => false
      | none => false
  | none => false)

-- A `poison` insert value poisons only the field it writes.
#guard (match withPair empty with
  | some st => match applyInstr st (some "u") (.insertvalue (.reg "p") .poison 1) with
      | some st' => match applyInstr st' (some "a") (.extractvalue (.reg "u") 1) with
          | some st'' => st''.get "a" == some .poison | none => false
      | none => false
  | none => false)
#guard (match withPair empty with
  | some st => match applyInstr st (some "u") (.insertvalue (.reg "p") .poison 1) with
      | some st' => match applyInstr st' (some "a") (.extractvalue (.reg "u") 0) with
          | some st'' => st''.get "a" == some (.word 44) | none => false
      | none => false
  | none => false)
-- An `undef` insert value reads as word 0, not poison.
#guard (match withPair empty with
  | some st => match applyInstr st (some "u") (.insertvalue (.reg "p") .undef 1) with
      | some st' => match applyInstr st' (some "a") (.extractvalue (.reg "u") 1) with
          | some st'' => st''.get "a" == some (.word 0) | none => false
      | none => false
  | none => false)

-- A non-register source has no pair to write into: the result havocs
-- through the choice witness (choice 6 is word 3), like a plain-word
-- source, instead of reporting either field.
#guard (match applyInstr { empty with choices := fun _ => 6 } (some "u")
    (.insertvalue .poison (.int 64 7) 0) with
  | some st => st.get "u" == some (.word 3) | none => false)
#guard (match applyInstr { empty with choices := fun _ => 6 } (some "q")
    (.binop .add {} 32 (.int 32 9) (.int 32 0)) with
  | some st => match applyInstr st (some "u") (.insertvalue (.reg "q") (.int 64 7) 1) with
      | some st' => st'.get "u" == some (.word 3) | none => false
  | none => false)
-- An unbound insert value rejects the instruction outright, field 1
-- included.
#guard (match withPair empty with
  | some st => (applyInstr st (some "u") (.insertvalue (.reg "p") (.reg "missing") 1)).isNone
  | none => false)
