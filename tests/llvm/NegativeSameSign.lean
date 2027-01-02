import Solver.Llvm.Semantics

/-! Negative soundness tests for `icmp samesign` edges the main negative
suites do not pin: the width-`0` fallback (the only `icmp` form whose
fallback has no paired untampered case here), the sign test at the exact
`2 ^ (w - 1)` boundary, masking of bits above the declared width before
the sign test, and poison in either operand. Each rejection is paired
with the untampered instruction, so a change that reads the sign at a
guessed width, or drops the flag, breaks this file. -/

open Klean.Llvm

private def empty : Rt := { mem := Mem.empty }

private def signState (x y : Nat) : Rt :=
  ({ empty with regs := [("x", .word x), ("y", .word y)] } : Rt)

-- Width `0` falls back to 32 bits for `icmpSameSign`, exactly as plain
-- `icmp` does: `1` and `2` are both non-negative at 32 bits, so the
-- unsigned comparison answers 1. The same instruction at width 1 masks
-- `2` to `0`, so the signs differ and it poisons instead, and with both
-- operands masked to the same sign bit it answers 0: the fallback is
-- the width, not the operands.
#guard (match applyInstr empty (some "c") (.icmpSameSign .ult 0 (.int 0 1) (.int 0 2)) with
  | some st => st.get "c" == some (.word 1) | none => false)
#guard (match applyInstr empty (some "c") (.icmpSameSign .ult 1 (.int 1 1) (.int 1 2)) with
  | some st => st.get "c" == some .poison | none => false)
#guard (match applyInstr empty (some "c") (.icmpSameSign .ult 1 (.int 1 1) (.int 1 1)) with
  | some st => st.get "c" == some (.word 0) | none => false)
-- At the fallback width the sign test still fires: `2147483647` is the
-- largest non-negative 32-bit word and `2147483648` is the smallest
-- negative one, so their signs differ and the result is poison, while
-- the plain comparison at the same width answers 1.
#guard (match applyInstr empty (some "c")
    (.icmpSameSign .ult 0 (.int 0 2147483647) (.int 0 2147483648)) with
  | some st => st.get "c" == some .poison | none => false)
#guard (match applyInstr empty (some "c") (.icmp .ult 0 (.int 0 2147483647) (.int 0 2147483648)) with
  | some st => st.get "c" == some (.word 1) | none => false)
-- Both operands at the fallback width read as negative, so the flag
-- agrees with the unflagged comparison.
#guard (match applyInstr empty (some "c") (.icmpSameSign .sgt 0 (.int 0 4294967295) (.int 0 4294967294)) with
  | some st => st.get "c" == some (.word 1) | none => false)

-- The sign test reads the sign bit of the *masked* word, not of the
-- stored register: `256` masks to `0` at width 8 (non-negative) and
-- `1` is non-negative, so the comparison answers; the unmasked reading
-- would call `256` negative and poison. `255` keeps its sign bit set
-- and poisons against `0`.
#guard (match applyInstr (signState 256 1) (some "c") (.icmpSameSign .eq 8 (.reg "x") (.reg "y")) with
  | some st => st.get "c" == some (.word 0) | none => false)
#guard (match applyInstr (signState 255 0) (some "c") (.icmpSameSign .eq 8 (.reg "x") (.reg "y")) with
  | some st => st.get "c" == some .poison | none => false)
#guard (match applyInstr (signState 128 1) (some "c") (.icmpSameSign .ult 8 (.reg "x") (.reg "y")) with
  | some st => st.get "c" == some .poison | none => false)
#guard (match applyInstr (signState 128 255) (some "c") (.icmpSameSign .ult 8 (.reg "x") (.reg "y")) with
  | some st => st.get "c" == some (.word 1) | none => false)

-- Poison in either operand poisons the result, and an unbound operand
-- rejects the instruction outright rather than defaulting to word 0.
#guard (match applyInstr empty (some "c") (.icmpSameSign .ult 8 .poison (.int 8 1)) with
  | some st => st.get "c" == some .poison | none => false)
#guard (match applyInstr empty (some "c") (.icmpSameSign .ult 8 (.int 8 1) .poison) with
  | some st => st.get "c" == some .poison | none => false)
#guard (applyInstr empty (some "c") (.icmpSameSign .ult 8 (.reg "missing") (.int 8 1))).isNone
#guard (applyInstr empty (some "c") (.icmpSameSign .ult 8 (.int 8 1) (.reg "missing"))).isNone
