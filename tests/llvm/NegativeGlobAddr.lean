import Solver.Llvm.Semantics

/-! Negative soundness tests for `Val.globAddr`, the constant expression
`ptrtoint (ptr @name to i64)`, which the other negative suites do not
pin at the checker: the default symbolic binding is block-tagged, so it
has no integer value at all, and a binding at or past `2 ^ 64` is
rejected the same way. Only a flat binding below `2 ^ 64` reads as a
word, masked to the operation width. Each rejection is paired with a
concrete binding that accepts, so a relaxation of `evalScalar` or of
`evalPtrtoint` breaks this file. -/

open Klean.Llvm

private def empty : Rt := { mem := Mem.empty }

-- The default binding is a block-tagged address: no integer value.
example : evalScalar empty 64 (Val.globAddr "g") = none := by decide
-- A binding at or past `2 ^ 64` is tagged too, whether it is exactly
-- the boundary or one block past it.
example : evalScalar { empty with globalAddr := fun _ => 2 ^ 64 } 64 (Val.globAddr "g")
    = none := by decide
example : evalScalar { empty with globalAddr := fun _ => 2 ^ 64 + 64 } 64 (Val.globAddr "g")
    = none := by decide
-- A flat binding below `2 ^ 64` reads as that word, at the boundary
-- and below it.
example : evalScalar { empty with globalAddr := fun _ => 64 } 64 (Val.globAddr "g")
    = some (.word 64) := by decide
example : evalScalar { empty with globalAddr := fun _ => 2 ^ 64 - 1 } 64 (Val.globAddr "g")
    = some (.word (2 ^ 64 - 1)) := by decide

-- `ptrtoint` of the constant address stops the replay under the
-- default binding and under a tagged one, but returns the flat word
-- under a concrete binding.
#guard (applyInstr empty (some "v") (Instr.ptrtoint 64 (Val.globAddr "g"))).isNone
#guard (applyInstr { empty with globalAddr := fun _ => 2 ^ 64 } (some "v")
    (Instr.ptrtoint 64 (Val.globAddr "g"))).isNone
#guard (match applyInstr { empty with globalAddr := fun _ => 64 } (some "v")
    (Instr.ptrtoint 64 (Val.globAddr "g")) with
  | some st => st.get "v" == some (.word 64) | none => false)
-- In a word position the flat binding is masked to the operation
-- width, not read as word 0 or as its low offset.
#guard (match applyInstr { empty with globalAddr := fun _ => 2 ^ 32 + 5 } (some "v")
    (Instr.binop .add {} 32 (Val.globAddr "g") (Val.int 32 0)) with
  | some st => st.get "v" == some (.word 5) | none => false)
#guard (applyInstr empty (some "v")
    (Instr.binop .add {} 32 (Val.globAddr "g") (Val.int 32 0))).isNone
-- A load through the constant address rejects even under a concrete
-- binding: no allocation of that identity exists.
#guard (applyInstr { empty with globalAddr := fun _ => 64 } (some "v")
    (Instr.load (.i 32) (Val.globAddr "g") 4)).isNone
-- Pointer equality compares the flat word under a concrete binding,
-- and distinguishes the tagged default from the same word.
#guard (match applyInstr { empty with globalAddr := fun _ => 64 } (some "c")
    (Instr.icmp .eq .ptr (Val.globAddr "g") (Val.int 64 64)) with
  | some st => st.get "c" == some (.word 1) | none => false)
#guard (match applyInstr { empty with globalAddr := fun _ => 64 } (some "c")
    (Instr.icmp .eq .ptr (Val.globAddr "g") (Val.int 64 65)) with
  | some st => st.get "c" == some (.word 0) | none => false)
#guard (match applyInstr { empty with globalAddr := fun _ => 64 } (some "c")
    (Instr.icmp .eq .ptr (Val.globAddr "g") (Val.globAddr "g")) with
  | some st => st.get "c" == some (.word 1) | none => false)

-- End to end: returning the constant address rejects under the
-- default symbolic binding and under a tagged one, and returns the
-- word under a concrete binding.
private def retGlobAddr : Fn := { name := "retGlobAddr", params := [], ret := .i 64, blocks := [
    ⟨"entry", [], .ret (some (Val.globAddr "g"))⟩] }
example : runEntry retGlobAddr 2 [] = none := by decide
example : runEntry retGlobAddr 2 [] { mem := Mem.empty, globalAddr := fun _ => 64 } = some 64
    := by decide
example : runEntry retGlobAddr 2 [] { mem := Mem.empty, globalAddr := fun _ => 2 ^ 64 } = none
    := by decide
