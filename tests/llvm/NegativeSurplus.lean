import Solver.Llvm.Semantics

/-! Negative soundness tests for instructions whose surplus operand the
extractor now refuses: a third binary operand, a second cast operand, a
second `freeze` operand, or a `getelementptr` with no index is lowered to
`Instr.extram`, which produces no state. Each rejection is paired with the
untampered instruction, which binds the value the first operands name. -/

open Klean.Llvm

private def empty : Rt := { mem := Mem.empty }

-- A binary operation with a surplus operand is `extram`: it binds no
-- result, instead of computing from the first two operands.
#guard (applyInstr empty (some "v")
    (.extram "add surplus operand" 32 (.int 32 1) (.int 32 2))).isNone
-- The untampered addition binds 3.
#guard (match applyInstr empty (some "v")
    (.binop .add {} 32 (.int 32 1) (.int 32 2)) with
  | some st => st.get "v" == some (.word 3) | none => false)
-- A cast with a surplus operand is `extram`, not the widened first value.
#guard (applyInstr empty (some "v")
    (.extram "zext surplus operand" 32 (.int 32 1) .undef)).isNone
-- The untampered widening binds the source word.
#guard (match applyInstr empty (some "v") (.zext 32 64 (.int 32 1)) with
  | some st => st.get "v" == some (.word 1) | none => false)
-- A `freeze` with a surplus operand is `extram`, not the frozen first
-- value.
#guard (applyInstr empty (some "v")
    (.extram "freeze surplus operand" 32 (.int 32 1) .undef)).isNone
-- The untampered freeze binds the concrete value.
#guard (match applyInstr empty (some "v") (.freeze (.i 32) (.int 32 1)) with
  | some st => st.get "v" == some (.word 1) | none => false)
-- A `getelementptr` with no index is `extram`, not the base address.
#guard (applyInstr empty (some "v")
    (.extram "getelementptr missing index" 32 .undef .undef)).isNone
-- The untampered `getelementptr` with an index binds the stepped address:
-- a zero index on a null base stays at the null address.
#guard (match applyInstr empty (some "v")
    (.gep (.i 32) .null [⟨.i 32, .int 32 0⟩]) with
  | some st => st.get "v" == some (.word 0) | none => false)
-- An `extram` terminator-shaped instruction does not bind even when the
-- surplus operand itself is well-formed.
#guard (applyInstr empty (some "v")
    (.extram "store surplus part" 32 (.int 32 1) (.int 32 2))).isNone
