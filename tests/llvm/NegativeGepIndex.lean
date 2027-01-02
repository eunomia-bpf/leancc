import Solver.Llvm.Semantics

/-! Negative soundness tests for `getelementptr` indices supplied through
registers: the existing suites pin constant negative and out-of-range
indices, but a register index reaches `gepOf` only after `idxVal` reads it
signed at the index type's declared width. A register holding the two's
complement of a negative index must therefore reject exactly as the
constant does — at the field guard, at the array stride, and past the end
of an allocated block — while the same register holding a valid index must
still resolve, and a poison register must defer to poison instead of
reading as zero. Each rejection is paired with the untampered register
case, so a change that masks the index unsigned, or that treats an
unbound register as zero, breaks this file. -/

open Klean.Llvm

private def empty : Rt := { mem := Mem.empty }

-- A register holding `2^32 - 1` at index width 32 is the constant `-1`
-- for the signed read, so a field index of that register rejects.
#guard (applyInstr { empty with regs := [("j", .word (2 ^ 32 - 1))] }
  (some "q") (.gep (.agg [.i 32, .i 32]) (.int 64 0)
    [⟨.i 64, .int 64 0⟩, ⟨.i 32, .reg "j"⟩])).isNone
-- The same register holding `1` selects the second field of a live
-- allocation (a block-0 base rejects every non-zero offset).
#guard (match applyInstr empty (some "p") (.alloca (.agg [.i 32, .i 32]) none) with
  | some st => (match applyInstr (st.set "j" (.word 1)) (some "q")
        (.gep (.agg [.i 32, .i 32]) (.reg "p")
          [⟨.i 64, .int 64 0⟩, ⟨.i 32, .reg "j"⟩]) with
      | some st' => st'.get "q" == some (.word (ptrOf 1 4)) | none => false)
  | none => false)
-- A register holding `2` is past the last field of a two-field aggregate.
#guard (applyInstr { empty with regs := [("j", .word 2)] }
  (some "q") (.gep (.agg [.i 32, .i 32]) (.int 64 0)
    [⟨.i 64, .int 64 0⟩, ⟨.i 32, .reg "j"⟩])).isNone
-- An unbound register index rejects, never as a zero field.
#guard (applyInstr empty (some "q") (.gep (.agg [.i 32, .i 32]) (.int 64 0)
  [⟨.i 64, .int 64 0⟩, ⟨.i 32, .reg "missing"⟩])).isNone
-- A poison register index defers to poison, not to a field address.
#guard (match applyInstr { empty with regs := [("j", .poison)] }
    (some "q") (.gep (.agg [.i 32, .i 32]) (.int 64 0)
      [⟨.i 64, .int 64 0⟩, ⟨.i 32, .reg "j"⟩]) with
  | some st => st.get "q" == some .poison | none => false)

-- A negative register index into an array strides backwards out of the
-- allocation: `ptrOf 1 0` less one element of four bytes wraps below the
-- block start, and the block bounds check rejects it.
#guard (match applyInstr empty (some "p") (.alloca (.i 32) (some (.int 64 2))) with
  | some st => (applyInstr (st.set "i" (.word (2 ^ 64 - 1))) (some "q")
      (.gep (.i 32) (.reg "p") [⟨.i 64, .reg "i"⟩])).isNone
  | none => false)
-- The same register holding `1` reaches the second element.
#guard (match applyInstr empty (some "p") (.alloca (.i 32) (some (.int 64 2))) with
  | some st => (applyInstr (st.set "i" (.word 1)) (some "q")
      (.gep (.i 32) (.reg "p") [⟨.i 64, .reg "i"⟩])).isSome
  | none => false)
-- A register holding `2` strides past the end of a two-element alloca.
#guard (match applyInstr empty (some "p") (.alloca (.i 32) (some (.int 64 2))) with
  | some st => (applyInstr (st.set "i" (.word 2)) (some "q")
      (.gep (.i 32) (.reg "p") [⟨.i 64, .reg "i"⟩])).isNone
  | none => false)
-- A poison register index on an allocation defers to poison, so the
-- subsequent load is never read through a defaulted offset.
#guard (match applyInstr empty (some "p") (.alloca (.i 32) (some (.int 64 2))) with
  | some st => (match applyInstr (st.set "i" .poison) (some "q")
        (.gep (.i 32) (.reg "p") [⟨.i 64, .reg "i"⟩]) with
      | some st' => st'.get "q" == some .poison | none => false)
  | none => false)
-- An unbound register index on an allocation rejects the instruction.
#guard (match applyInstr empty (some "p") (.alloca (.i 32) (some (.int 64 2))) with
  | some st => (applyInstr st (some "q")
      (.gep (.i 32) (.reg "p") [⟨.i 64, .reg "missing"⟩])).isNone
  | none => false)

-- The signed read uses the index type's width: a register holding `2^8 - 1`
-- is `-1` at width 8 but a large positive index at width 32, and only the
-- width-8 reading rejects on the field guard.
#guard (applyInstr { empty with regs := [("j", .word (2 ^ 8 - 1))] }
  (some "q") (.gep (.agg [.i 32, .i 32]) (.int 64 0)
    [⟨.i 64, .int 64 0⟩, ⟨.i 8, .reg "j"⟩])).isNone
#guard (applyInstr { empty with regs := [("j", .word (2 ^ 8 - 1))] }
  (some "q") (.gep (.agg [.i 32, .i 32]) (.int 64 0)
    [⟨.i 64, .int 64 0⟩, ⟨.i 32, .reg "j"⟩])).isNone
-- At width 32 a register holding `1` still selects the second field, so
-- the two rejections above are attributable to the signed value, not to
-- any register index.
#guard (match applyInstr empty (some "p") (.alloca (.agg [.i 32, .i 32]) none) with
  | some st => (match applyInstr (st.set "j" (.word 1)) (some "q")
        (.gep (.agg [.i 32, .i 32]) (.reg "p")
          [⟨.i 64, .int 64 0⟩, ⟨.i 8, .reg "j"⟩]) with
      | some st' => st'.get "q" == some (.word (ptrOf 1 4)) | none => false)
  | none => false)

-- A second array index below zero on a nested array type strides
-- backwards out of the first element, so the final offset is negative
-- and the block bounds check rejects it.
#guard (applyInstr { empty with regs := [("j", .word (2 ^ 32 - 1))] }
  (some "q") (.gep (.arr 3 (.arr 5 (.i 16))) (.int 64 0)
    [⟨.i 64, .int 64 0⟩, ⟨.i 32, .reg "j"⟩, ⟨.i 32, .int 32 0⟩])).isNone
-- The same nested path with a zero register index stays in bounds.
#guard (match applyInstr { empty with regs := [("j", .word 0)] }
    (some "q") (.gep (.arr 3 (.arr 5 (.i 16))) (.int 64 0)
      [⟨.i 64, .int 64 0⟩, ⟨.i 32, .reg "j"⟩, ⟨.i 32, .int 32 0⟩]) with
  | some st => st.get "q" == some (.word 0) | none => false)
