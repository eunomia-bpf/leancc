import Solver.Llvm.Semantics

/-! Negative soundness tests for aggregate member access: an index outside
`{0, 1}`, a source that holds no tracked pair, a non-register source, and
an insert into a missing pair must never read or write a tracked field —
they havoc through the choice witness instead — while an unbound insert
value rejects the instruction outright and a poison insert propagates
into the field it writes. Each rejection is paired with the untampered
pair read or write, so a havoc is attributable to the tampered index,
source or value, not to a wholesale refusal of member access. -/

open Klean.Llvm

private def empty : Rt := { mem := Mem.empty }

-- `200 + 100` wraps to 44 with overflow flag 1, so the pair is `(44, 1)`.
private def withPair (r : Rt) : Option Rt :=
  applyInstr r (some "p") (.checked .add false 8 (.int 64 200) (.int 64 100))

-- The untampered fields read back exactly.
#guard (match withPair empty with
  | some st => match applyInstr st (some "a") (.extractvalue (.reg "p") 0) with
      | some st' => st'.get "a" == some (.word 44) | none => false
  | none => false)
#guard (match withPair empty with
  | some st => match applyInstr st (some "a") (.extractvalue (.reg "p") 1) with
      | some st' => st'.get "a" == some (.word 1) | none => false
  | none => false)

-- Field 2 does not exist: the read havocs through the choice witness
-- (choice 6 is word 3), never reporting either tracked field.
#guard (match withPair { empty with choices := fun _ => 6 } with
  | some st => match applyInstr st (some "a") (.extractvalue (.reg "p") 2) with
      | some st' => st'.get "a" == some (.word 3) | none => false
  | none => false)
-- An odd choice havocs to poison, not to a tracked field either.
#guard (match withPair { empty with choices := fun _ => 1 } with
  | some st => match applyInstr st (some "a") (.extractvalue (.reg "p") 2) with
      | some st' => st'.get "a" == some .poison | none => false
  | none => false)

-- A register holding a plain word is not a pair: reading field 0 havocs
-- instead of returning the word.
#guard (match applyInstr { empty with choices := fun _ => 6 } (some "q")
    (.binop .add {} 32 (.int 32 9) (.int 32 0)) with
  | some st => match applyInstr st (some "a") (.extractvalue (.reg "q") 0) with
      | some st' => st'.get "a" == some (.word 3) | none => false
  | none => false)
-- Non-register sources havoc the same way: poison, undef and a literal
-- have no tracked fields.
#guard (match withPair { empty with choices := fun _ => 6 } with
  | some st => match applyInstr st (some "a") (.extractvalue .poison 0) with
      | some st' => st'.get "a" == some (.word 3) | none => false
  | none => false)
#guard (match withPair { empty with choices := fun _ => 6 } with
  | some st => match applyInstr st (some "a") (.extractvalue .undef 0) with
      | some st' => st'.get "a" == some (.word 3) | none => false
  | none => false)
#guard (match withPair { empty with choices := fun _ => 6 } with
  | some st => match applyInstr st (some "a") (.extractvalue (.int 32 7) 0) with
      | some st' => st'.get "a" == some (.word 3) | none => false
  | none => false)
-- An unbound source havocs too: it is not a tracked pair, so the read
-- does not reject the way an unbound operand of a binop would.
#guard (match applyInstr { empty with choices := fun _ => 6 } (some "a")
    (.extractvalue (.reg "missing") 0) with
  | some st => st.get "a" == some (.word 3) | none => false)

-- Inserting at field 0 keeps the overflow flag in field 1.
#guard (match withPair empty with
  | some st => match applyInstr st (some "u") (.insertvalue (.reg "p") (.int 64 42) 0) with
      | some st' => match applyInstr st' (some "b") (.extractvalue (.reg "u") 1) with
          | some st'' => st''.get "b" == some (.word 1) | none => false
      | none => false
  | none => false)
-- Inserting at field 2 writes no pair at all: the result havocs, and a
-- later read of it havocs again instead of reporting a field.
#guard (match withPair { empty with choices := fun _ => 6 } with
  | some st => match applyInstr st (some "u") (.insertvalue (.reg "p") (.int 64 42) 2) with
      | some st' => st'.get "u" == some (.word 3) | none => false
  | none => false)
#guard (match withPair { empty with choices := fun _ => 6 } with
  | some st => match applyInstr st (some "u") (.insertvalue (.reg "p") (.int 64 42) 2) with
      | some st' => match applyInstr st' (some "a") (.extractvalue (.reg "u") 0) with
          | some st'' => st''.get "a" == some (.word 3) | none => false
      | none => false
  | none => false)
-- Inserting into a missing register havocs, like the bad-index insert.
#guard (match applyInstr { empty with choices := fun _ => 6 } (some "u")
    (.insertvalue (.reg "missing") (.int 64 1) 0) with
  | some st => st.get "u" == some (.word 3) | none => false)

-- A poison insert value propagates into the written field while the
-- other field stays intact.
#guard (match withPair empty with
  | some st => match applyInstr st (some "u") (.insertvalue (.reg "p") .poison 0) with
      | some st' => match applyInstr st' (some "a") (.extractvalue (.reg "u") 0) with
          | some st'' => st''.get "a" == some .poison | none => false
      | none => false
  | none => false)
#guard (match withPair empty with
  | some st => match applyInstr st (some "u") (.insertvalue (.reg "p") .poison 0) with
      | some st' => match applyInstr st' (some "b") (.extractvalue (.reg "u") 1) with
          | some st'' => st''.get "b" == some (.word 1) | none => false
      | none => false
  | none => false)
-- An unbound insert value rejects the whole instruction: unlike an
-- unbound source, it is an operand the write cannot proceed without.
#guard (match withPair empty with
  | some st => (applyInstr st (some "u") (.insertvalue (.reg "p") (.reg "missing") 0)).isNone
  | none => false)
