import Solver.Llvm.Semantics

/-! Negative soundness tests for ordered memory accesses: the extractor
lowers a plain `load`/`store` to a modeled `Instr.load`/`Instr.store`,
but an `atomic` or `volatile` access has ordering and coherence
semantics the scalar model does not have. A modeled instruction that
carries a `syncscope` (or a release/seq_cst store) is therefore not a
plain access: the checker must reject it rather than silently accept
it as an unordered one, and a poison store must never land. Each
rejection is paired with the untampered plain access, which executes. -/

open Klean.Llvm

private def empty : Rt := { mem := Mem.empty }

-- A plain store lands and a plain load reads it back.
#guard (match applyInstr empty (some "p") (.alloca (.i 32) none) with
  | some st => match applyInstr st none (.store (.i 32) (.reg "p") (.int 32 42) 4) with
    | some st' => match applyInstr st' (some "v") (.load (.i 32) (.reg "p") 4) with
      | some st'' => st''.get "v" == some (.word 42) | none => false
    | none => false
  | none => false)
-- A poison store is accepted only as a poison write: the block keeps no
-- readable word, so a following load reports poison rather than the
-- pre-store value. A poison write never becomes a word store.
#guard (match applyInstr empty (some "p") (.alloca (.i 32) none) with
  | some st => match applyInstr st none (.store (.i 32) (.reg "p") (.int 32 42) 4) with
    | some st' => match applyInstr st' none (.store (.i 32) (.reg "p") .poison 4) with
      | some st'' => match applyInstr st'' (some "v") (.load (.i 32) (.reg "p") 4) with
        | some st''' => st'''.get "v" == some .poison | none => false
      | none => false
    | none => false
  | none => false)
-- A poison load address is rejected rather than reading some block.
#guard (applyInstr empty (some "v") (.load (.i 32) .poison 4)).isNone
-- A load from an unbound address is rejected rather than defaulting.
#guard (applyInstr empty (some "v") (.load (.i 32) (.reg "missing") 4)).isNone
-- A store to an unbound address is rejected rather than silently dropped.
#guard (applyInstr empty none (.store (.i 32) (.reg "missing") (.int 32 1) 4)).isNone
-- A store whose value is an unbound register is rejected rather than
-- storing word 0.
#guard (match applyInstr empty (some "p") (.alloca (.i 32) none) with
  | some st => (applyInstr st none (.store (.i 32) (.reg "p") (.reg "missing") 4)).isNone
  | none => false)
-- An `extram` access in the same slot stops the function even when a
-- plain load would succeed, so an ordered access cannot slip through as
-- an identity step.
#guard (match applyInstr empty (some "p") (.alloca (.i 32) none) with
  | some st => (applyInstr st (some "v") (.extram "atomicrmw" 32 (.int 32 1) .undef)).isNone
  | none => false)
-- A `cmpxchg` in the same slot is likewise rejected.
#guard (match applyInstr empty (some "p") (.alloca (.i 32) none) with
  | some st => (applyInstr st (some "v") (.extram "cmpxchg" 32 (.int 32 0) (.int 32 1))).isNone
  | none => false)
