import Solver.Llvm.Semantics

/-! Negative soundness tests for `udiv`/`sdiv`/`urem`/`srem` axes the main
negative suites do not pin together: remainders use truncated (not floored)
signed division, an `exact` remainder with a nonzero residue defers to
poison while `exact` on a remainder operation never fires, width-`0` and
over-wide words are masked before the divisor test, and `ptrtoint` of a
word at or above `2 ^ 64` has no address at any destination width. Each
rejection is paired with the untampered case, so a change that floors
signed remainders, checks the divisor before masking, or truncates a
tagged word breaks this file. -/

open Klean.Llvm

private def empty : Rt := { mem := Mem.empty }

-- Signed remainders take the dividend's sign (truncated division), so a
-- negative dividend over a positive divisor keeps its sign bit instead of
-- the floored remainder's complement: -6 rem 4 is -2, not 2.
example : evalBinary .srem {} 8 (.word 250) (.word 4) = some (.word 254) := by decide
-- A negative divisor flips the quotient, not the remainder's sign: 6 rem
-- -6 is 0, and -6 rem -4 is -2.
example : evalBinary .srem {} 8 (.word 6) (.word 250) = some (.word 0) := by decide
example : evalBinary .srem {} 8 (.word 250) (.word 252) = some (.word 254) := by decide
-- The matching quotients truncate toward zero, never floor: -6 / 3 is
-- -2, and 7 / -3 is -2 (floored division would give -3).
example : evalBinary .sdiv {} 8 (.word 250) (.word 3) = some (.word 254) := by decide
example : evalBinary .sdiv {} 8 (.word 7) (.word 253) = some (.word 254) := by decide
-- The untampered positive forms keep their ordinary values.
example : evalBinary .srem {} 8 (.word 7) (.word 3) = some (.word 1) := by decide
example : evalBinary .sdiv {} 8 (.word 7) (.word 253) = some (.word 254) := by decide

-- `exact` defers to poison only for the quotient operations: a remainder
-- with a nonzero residue is still a word, and an exact quotient whose
-- residue is zero keeps its value.
example : evalBinary .urem { exact := true } 8 (.word 7) (.word 3) = some (.word 1) := by decide
example : evalBinary .srem { exact := true } 8 (.word 250) (.word 4) = some (.word 254) := by decide
example : evalBinary .udiv { exact := true } 8 (.word 7) (.word 3) = some .poison := by decide
example : evalBinary .sdiv { exact := true } 8 (.word 250) (.word 4) = some .poison := by decide
example : evalBinary .sdiv { exact := true } 8 (.word 250) (.word 3) = some (.word 254) := by decide
-- `exact` on the remainder operations is inert even for a zero divisor's
-- neighbour: the divisor test, not the flag, rejects.
example : evalBinary .urem { exact := true } 8 (.word 7) (.word 0) = none := by decide

-- Operands are masked to the operation width before the divisor test, so
-- an over-wide zero divisor is still zero and an over-wide dividend is
-- divided at its low bits.
example : evalBinary .udiv {} 8 (.word (2 ^ 8 + 5)) (.word (2 ^ 8)) = none := by decide
example : evalBinary .udiv {} 8 (.word (2 ^ 8 + 5)) (.word (2 ^ 8 + 1)) = some (.word 5) := by decide
example : evalBinary .sdiv {} 8 (.word (2 ^ 8 + 128)) (.word (2 ^ 8 + 255)) = none := by decide
example : evalBinary .sdiv {} 8 (.word (2 ^ 8 + 7)) (.word (2 ^ 8 + 253)) = some (.word 254) := by decide
-- At width `0` every word masks to `0`, so every division and remainder
-- is by zero: `none`, never a default-width quotient.
example : evalBinary .udiv {} 0 (.word 5) (.word 1) = none := by decide
example : evalBinary .sdiv {} 0 (.word 5) (.word 1) = none := by decide
example : evalBinary .urem {} 0 (.word 5) (.word 1) = none := by decide
example : evalBinary .srem {} 0 (.word 5) (.word 1) = none := by decide

-- The same rejections through `applyInstr`: a by-zero division and the
-- signed-minimum-by-minus-one quotient reject the whole instruction.
#guard (applyInstr empty (some "v") (.binop .srem {} 8 (.int 8 128) (.int 8 255))).isNone
#guard (applyInstr empty (some "v") (.binop .urem {} 8 (.int 8 5) (.int 8 0))).isNone
#guard (match applyInstr empty (some "v") (.binop .srem {} 8 (.int 8 250) (.int 8 4)) with
  | some st => st.get "v" == some (.word 254) | none => false)
#guard (match applyInstr empty (some "v") (.binop .udiv {} 8 (.int 8 7) (.int 8 3)) with
  | some st => st.get "v" == some (.word 2) | none => false)

-- `evalPtrtoint` itself has no address at or above `2 ^ 64`, at any
-- destination width; the boundary word is rejected, one below it masks.
example : evalPtrtoint 64 (.word (2 ^ 64)) = none := by decide
example : evalPtrtoint 32 (.word (2 ^ 64)) = none := by decide
example : evalPtrtoint 64 (.word (2 ^ 64 + 7)) = none := by decide
example : evalPtrtoint 64 (.word (2 ^ 64 - 1)) = some (.word (2 ^ 64 - 1)) := by decide
example : evalPtrtoint 32 (.word (2 ^ 64 - 1)) = some (.word (2 ^ 32 - 1)) := by decide
-- The boundary cannot be smuggled through `applyInstr` either: an
-- `int` operand masks to 64 bits first, so `2 ^ 64` reads as the flat
-- word 0, while a tagged word still rejects the whole instruction.
#guard (match applyInstr empty (some "v") (Instr.ptrtoint 64 (.int 64 (2 ^ 64))) with
  | some st => st.get "v" == some (.word 0) | none => false)
#guard (match applyInstr { empty with regs := [("p", .word (ptrOf 1 7))] }
    (some "v") (Instr.ptrtoint 64 (.reg "p")) with
  | none => true | _ => false)
