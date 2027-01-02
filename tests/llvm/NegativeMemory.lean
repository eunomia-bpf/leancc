import Solver.Llvm.Semantics

/-! Negative soundness tests for `load`/`store` byte bounds, element widths
and poisoned pointers that the main negative suites do not pin: a load or
store crossing the end of a block, a width wider than the initialised
footprint, a pointer-width store into an `i32` block, a zero-count
allocation, a flat address with no block, and a poison pointer held in a
register must all be rejected (`none` / poison), never read or write bytes
outside the allocation. Each rejection is a kernel computation paired with
the untampered access at the same address, so a bounds or width check that
quietly widens breaks this file. -/

open Klean.Llvm

private def empty : Rt := { mem := Mem.empty }

-- A load crossing the end of an 8-byte block rejects; the last byte alone
-- is still readable.
#guard (match applyInstr empty (some "p") (.alloca (.i 32) (some (.int 64 2))) with
  | some st =>
      match applyInstr st (some "q") (.gep (.i 8) (.reg "p") [⟨.i 64, .int 64 7⟩]) with
      | some st' =>
          match applyInstr st' none (.store (.i 8) (.reg "q") (.int 8 9) 1) with
          | some st'' => (applyInstr st'' (some "v") (.load (.i 32) (.reg "q") 1)).isNone &&
              (match applyInstr st'' (some "v") (.load (.i 8) (.reg "q") 1) with
                | some st''' => st'''.get "v" == some (.word 9) | none => false)
          | none => false
      | none => false
  | none => false)

-- A store crossing the end of a 4-byte block rejects; a 2-byte store at the
-- same offset fits and reads back.
#guard (match applyInstr empty (some "p") (.alloca (.i 32) none) with
  | some st =>
      match applyInstr st (some "q") (.gep (.i 8) (.reg "p") [⟨.i 64, .int 64 2⟩]) with
      | some st' => (applyInstr st' none (.store (.i 32) (.reg "q") (.int 32 7) 1)).isNone &&
          (match applyInstr st' none (.store (.i 16) (.reg "q") (.int 16 7) 1) with
            | some st'' => (match applyInstr st'' (some "v") (.load (.i 16) (.reg "q") 1) with
                | some st''' => st'''.get "v" == some (.word 7) | none => false)
            | none => false)
      | none => false
  | none => false)

-- A load wider than the initialised footprint rejects; the stored width
-- reads back.
#guard (match applyInstr empty (some "p") (.alloca (.i 32) none) with
  | some st =>
      match applyInstr st none (.store (.i 16) (.reg "p") (.int 16 42) 2) with
      | some st' => (applyInstr st' (some "v") (.load (.i 32) (.reg "p") 4)).isNone &&
          (match applyInstr st' (some "v") (.load (.i 16) (.reg "p") 2) with
            | some st'' => st''.get "v" == some (.word 42) | none => false)
      | none => false
  | none => false)

-- A narrow store initialises only its own byte: a wide load rejects while
-- the byte itself reads back.
#guard (match applyInstr empty (some "p") (.alloca (.i 32) none) with
  | some st =>
      match applyInstr st none (.store (.i 8) (.reg "p") (.int 8 200) 1) with
      | some st' => (applyInstr st' (some "v") (.load (.i 32) (.reg "p") 4)).isNone &&
          (match applyInstr st' (some "v") (.load (.i 8) (.reg "p") 1) with
            | some st'' => st''.get "v" == some (.word 200) | none => false)
      | none => false
  | none => false)

-- One poisoned half poisons the whole wide load; the clean half still
-- reads back as a word.
#guard (match applyInstr empty (some "p") (.alloca (.i 32) none) with
  | some st =>
      match applyInstr st (some "q") (.gep (.i 8) (.reg "p") [⟨.i 64, .int 64 2⟩]) with
      | some st' =>
          match applyInstr st' none (.store (.i 16) (.reg "p") (.int 16 7) 2) with
          | some st'' =>
              match applyInstr st'' none (.store (.i 16) (.reg "q") .poison 2) with
              | some st''' =>
                  (match applyInstr st''' (some "v") (.load (.i 32) (.reg "p") 4) with
                    | some st'''' => st''''.get "v" == some .poison | none => false) &&
                  (match applyInstr st''' (some "v") (.load (.i 16) (.reg "p") 2) with
                    | some st'''' => st''''.get "v" == some (.word 7) | none => false)
              | none => false
          | none => false
      | none => false
  | none => false)

-- A zero-count allocation has no bytes: every access rejects, while a
-- one-element allocation round-trips.
#guard (match applyInstr empty (some "p") (.alloca (.i 32) (some (.int 64 0))) with
  | some st => (applyInstr st (some "v") (.load (.i 8) (.reg "p") 1)).isNone &&
      (applyInstr st none (.store (.i 8) (.reg "p") (.int 8 5) 1)).isNone
  | none => false)
#guard (match applyInstr empty (some "p") (.alloca (.i 32) none) with
  | some st =>
      match applyInstr st none (.store (.i 8) (.reg "p") (.int 8 5) 1) with
      | some st' => (match applyInstr st' (some "v") (.load (.i 8) (.reg "p") 1) with
          | some st'' => st''.get "v" == some (.word 5) | none => false)
      | none => false
  | none => false)

-- A pointer-width store needs eight bytes: it rejects in an `i32` block
-- and succeeds in a pointer block.
#guard (match applyInstr empty (some "p") (.alloca (.i 32) none) with
  | some st => (applyInstr st none (.store .ptr (.reg "p") (.int 64 9) 8)).isNone
  | none => false)
#guard (match applyInstr empty (some "p") (.alloca .ptr none) with
  | some st => (applyInstr st none (.store .ptr (.reg "p") (.int 64 9) 8)).isSome
  | none => false)

-- A flat address with no allocation behind it rejects loads and stores.
#guard (applyInstr empty (some "v") (.load (.i 8) (.int 64 0) 1)).isNone
#guard (applyInstr empty none (.store (.i 8) (.int 64 0) (.int 8 1) 1)).isNone

-- A poison pointer held in a register rejects loads and stores, where a
-- real block pointer bound the same way round-trips.
#guard (applyInstr { empty with regs := [("p", .poison)], mem := (Mem.empty.alloc 4).1 }
    (some "v") (.load (.i 32) (.reg "p") 4)).isNone
#guard (applyInstr { empty with regs := [("p", .poison)], mem := (Mem.empty.alloc 4).1 }
    none (.store (.i 32) (.reg "p") (.int 32 42) 4)).isNone
#guard (match applyInstr { { empty with mem := (Mem.empty.alloc 4).1 }
      with regs := [("p", .word (ptrOf 1 0))] } none
      (.store (.i 32) (.reg "p") (.int 32 42) 4) with
  | some st => (match applyInstr st (some "v") (.load (.i 32) (.reg "p") 4) with
      | some st' => st'.get "v" == some (.word 42) | none => false)
  | none => false)

-- Narrow loads read only their own bytes: `i8` takes the low byte, `i16`
-- the low two.
#guard (match applyInstr empty (some "p") (.alloca (.i 32) none) with
  | some st =>
      match applyInstr st none (.store (.i 32) (.reg "p") (.int 32 300) 4) with
      | some st' =>
          (match applyInstr st' (some "v") (.load (.i 8) (.reg "p") 1) with
            | some st'' => st''.get "v" == some (.word 44) | none => false) &&
          (match applyInstr st' (some "v") (.load (.i 16) (.reg "p") 2) with
            | some st'' => st''.get "v" == some (.word 300) | none => false)
      | none => false
  | none => false)

-- An `i24` load reads exactly three bytes, not the stored word's fourth.
#guard (match applyInstr empty (some "p") (.alloca (.i 32) none) with
  | some st =>
      match applyInstr st none (.store (.i 32) (.reg "p") (.int 32 16909060) 4) with
      | some st' =>
          (match applyInstr st' (some "v") (.load (.i 24) (.reg "p") 4) with
            | some st'' => st''.get "v" == some (.word 131844) | none => false) &&
          (match applyInstr st' (some "v") (.load (.i 32) (.reg "p") 4) with
            | some st'' => st''.get "v" == some (.word 16909060) | none => false)
      | none => false
  | none => false)

-- A `gep` past the end of the block rejects; one inside it round-trips.
#guard (match applyInstr empty (some "p") (.alloca (.i 32) (some (.int 64 2))) with
  | some st => (applyInstr st (some "q") (.gep (.i 32) (.reg "p") [⟨.i 64, .int 64 3⟩])).isNone
  | none => false)
#guard (match applyInstr empty (some "p") (.alloca (.i 32) (some (.int 64 2))) with
  | some st =>
      match applyInstr st (some "q") (.gep (.i 32) (.reg "p") [⟨.i 64, .int 64 1⟩]) with
      | some st' =>
          match applyInstr st' none (.store (.i 32) (.reg "q") (.int 32 99) 4) with
          | some st'' => (match applyInstr st'' (some "v") (.load (.i 32) (.reg "q") 4) with
              | some st''' => st'''.get "v" == some (.word 99) | none => false)
          | none => false
      | none => false
  | none => false)
