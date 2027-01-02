import Solver.Llvm.Semantics

/-! Negative soundness tests for the `gep` axes the other negative suites do
not pin: an index that walks before the block it started in, a field index
past the end of an aggregate, a second index into a scalar element, and a
poison index. Each rejection is a kernel computation paired with the
untampered index that stays inside the block. -/

open Klean.Llvm

private def empty : Rt := { mem := Mem.empty }

-- A negative first index from the block start walks before the block:
-- the offset wraps below zero, so the result rejects instead of naming
-- word 0 of a previous allocation.
#guard (match applyInstr empty (some "p") (.alloca (.i 32) (some (.int 64 3))) with
  | some st => (applyInstr st (some "q") (.gep (.i 32) (.reg "p") [⟨.i 64, .int 64 (-1)⟩])).isNone
  | none => false)
-- The same block accepts the last in-range index, so the rejection above
-- is attributable to the negative index, not to the allocation.
#guard (match applyInstr empty (some "p") (.alloca (.i 32) (some (.int 64 3))) with
  | some st => match applyInstr st (some "q") (.gep (.i 32) (.reg "p") [⟨.i 64, .int 64 2⟩]) with
    | some st' => st'.get "q" == some (.word (ptrOf 1 8)) | none => false
  | none => false)
-- Stepping back two from the second element lands before the block, even
-- though each step alone is a legal displacement from a valid base.
#guard (match applyInstr empty (some "p") (.alloca (.i 32) (some (.int 64 3))) with
  | some st => match applyInstr st (some "q") (.gep (.i 32) (.reg "p") [⟨.i 64, .int 64 1⟩]) with
    | some st' => (applyInstr st' (some "r") (.gep (.i 32) (.reg "q") [⟨.i 64, .int 64 (-2)⟩])).isNone
    | none => false
  | none => false)
-- Stepping back one from the second element reaches the first: the
-- negative index is rejected only when the walk leaves the block.
#guard (match applyInstr empty (some "p") (.alloca (.i 32) (some (.int 64 3))) with
  | some st => match applyInstr st (some "q") (.gep (.i 32) (.reg "p") [⟨.i 64, .int 64 1⟩]) with
    | some st' => match applyInstr st' (some "r") (.gep (.i 32) (.reg "q") [⟨.i 64, .int 64 (-1)⟩]) with
      | some st'' => st''.get "r" == some (.word (ptrOf 1 0)) | none => false
    | none => false
  | none => false)

-- A field index past the end of a two-field aggregate rejects, and a
-- negative field index rejects for the same reason: fields are indexed
-- from zero, not from the block start.
#guard (applyInstr empty (some "q") (.gep (.agg [.i 8, .i 32]) (.int 64 0)
  [⟨.i 64, .int 64 0⟩, ⟨.i 64, .int 64 2⟩])).isNone
#guard (applyInstr empty (some "q") (.gep (.agg [.i 8, .i 32]) (.int 64 0)
  [⟨.i 64, .int 64 0⟩, ⟨.i 64, .int 64 (-1)⟩])).isNone
-- The second field of an allocated aggregate is at offset 4, so the
-- rejections above are attributable to the field index, not the type.
#guard (match applyInstr empty (some "p") (.alloca (.agg [.i 8, .i 32]) (some (.int 64 1))) with
  | some st => match applyInstr st (some "q")
      (.gep (.agg [.i 8, .i 32]) (.reg "p") [⟨.i 64, .int 64 0⟩, ⟨.i 64, .int 64 1⟩]) with
    | some st' => st'.get "q" == some (.word (ptrOf 1 4)) | none => false
  | none => false)
-- A negative index into an array element rejects even from a null base:
-- the array element stride is signed, but the result must stay in block 0.
#guard (applyInstr empty (some "q") (.gep (.arr 2 (.i 32)) (.int 64 0)
  [⟨.i 64, .int 64 0⟩, ⟨.i 64, .int 64 (-1)⟩])).isNone

-- A second index into a scalar element has nothing to descend into and
-- rejects; the same base with a single index is the identity.
#guard (applyInstr empty (some "q") (.gep (.i 32) (.int 64 0)
  [⟨.i 64, .int 64 0⟩, ⟨.i 64, .int 64 0⟩])).isNone
#guard (match applyInstr empty (some "q") (.gep (.i 32) (.int 64 0) [⟨.i 64, .int 64 0⟩]) with
  | some st => st.get "q" == some (.word 0) | none => false)

-- A poison index defers to poison instead of a concrete offset, so a
-- later load through the result reads poison rather than word 0.
#guard (match applyInstr empty (some "q") (.gep (.i 32) (.int 64 0) [⟨.i 64, .poison⟩]) with
  | some st => st.get "q" == some .poison | none => false)
-- An unbound index register rejects rather than defaulting to index 0.
#guard (applyInstr empty (some "q") (.gep (.i 32) (.int 64 0) [⟨.i 64, .reg "missing"⟩])).isNone

-- A null base with no steps is the identity on zero, but a non-null
-- block-0 base with no steps is accepted as itself: the empty walk only
-- rejects when the offset disagrees with the base it started from.
#guard (applyInstr empty (some "q") (.gep (.i 32) (.int 64 5) [])).isSome
#guard (match applyInstr empty (some "q") (.gep (.i 32) (.int 64 5) []) with
  | some st => st.get "q" == some (.word 5) | none => false)
