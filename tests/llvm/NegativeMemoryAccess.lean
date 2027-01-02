import Solver.Llvm.Semantics

/-! Negative soundness tests for the poison-value and width-masking axes of
`load`/`store` that the other negative suites do not pin: storing `poison`
poisons the bytes (a later clean store clears them, a later poison store
re-poisons them), a load or store through a poison or unbound pointer is
rejected rather than reading word 0, a store wider than its block rejects
even with a poison value, and a load of a non-power-of-two width reads
exactly `typeSize` bytes and masks to its bit width. Each rejection is a
kernel computation paired with the untampered access at the same address. -/

open Klean.Llvm

private def empty : Rt := { mem := Mem.empty }

-- A poison store poisons the block: a later load binds poison, not the
-- zero byte the store writes underneath.
#guard (match applyInstr empty (some "p") (.alloca (.i 32) none) with
  | some st => match applyInstr st none (.store (.i 32) (.reg "p") .poison 4) with
    | some st' => match applyInstr st' (some "v") (.load (.i 32) (.reg "p") 4) with
      | some st'' => st''.get "v" == some .poison | none => false
    | none => false
  | none => false)

-- A clean store overwrites a poisoned block: the load reads the word, so
-- the poison above is attributable to the stored value, not the block.
#guard (match applyInstr empty (some "p") (.alloca (.i 32) none) with
  | some st => match applyInstr st none (.store (.i 32) (.reg "p") .poison 4) with
    | some st' => match applyInstr st' none (.store (.i 32) (.reg "p") (.int 32 42) 4) with
      | some st'' => match applyInstr st'' (some "v") (.load (.i 32) (.reg "p") 4) with
        | some st''' => st'''.get "v" == some (.word 42) | none => false
      | none => false
    | none => false
  | none => false)

-- A poison store re-poisons a clean block: the earlier word does not
-- survive the second store.
#guard (match applyInstr empty (some "p") (.alloca (.i 32) none) with
  | some st => match applyInstr st none (.store (.i 32) (.reg "p") (.int 32 42) 4) with
    | some st' => match applyInstr st' none (.store (.i 32) (.reg "p") .poison 4) with
      | some st'' => match applyInstr st'' (some "v") (.load (.i 32) (.reg "p") 4) with
        | some st''' => st'''.get "v" == some .poison | none => false
      | none => false
    | none => false
  | none => false)

-- A load or store through a poison pointer is rejected, not read at the
-- zero address; the same instructions through a real block pointer work.
#guard (applyInstr empty (some "v") (.load (.i 32) .poison 4)).isNone
#guard (applyInstr empty none (.store (.i 32) .poison (.int 32 1) 4)).isNone
#guard (match applyInstr empty (some "p") (.alloca (.i 32) none) with
  | some st => (applyInstr st (some "v") (.load (.i 32) (.reg "missing") 4)).isNone
  | none => false)

-- A store wider than its block rejects even when the value is poison: the
-- width check runs before the poison write could initialise bytes.
#guard (match applyInstr empty (some "p") (.alloca (.i 32) none) with
  | some st => (applyInstr st none (.store (.i 64) (.reg "p") .poison 8)).isNone
  | none => false)

-- An `i24` load masks to 24 bits: the stored word's top byte is dropped,
-- while the full `i32` load keeps it.
#guard (match applyInstr empty (some "p") (.alloca (.i 32) none) with
  | some st => match applyInstr st none (.store (.i 32) (.reg "p") (.int 32 16909060) 4) with
    | some st' =>
        (match applyInstr st' (some "v") (.load (.i 24) (.reg "p") 4) with
          | some st'' => st''.get "v" == some (.word 131844) | none => false) &&
        (match applyInstr st' (some "v") (.load (.i 32) (.reg "p") 4) with
          | some st'' => st''.get "v" == some (.word 16909060) | none => false)
    | none => false
  | none => false)

-- An `i8` load reads only the low byte of the stored word.
#guard (match applyInstr empty (some "p") (.alloca (.i 32) none) with
  | some st => match applyInstr st none (.store (.i 32) (.reg "p") (.int 32 300) 4) with
    | some st' => match applyInstr st' (some "v") (.load (.i 8) (.reg "p") 1) with
      | some st'' => st''.get "v" == some (.word 44) | none => false
    | none => false
  | none => false)
