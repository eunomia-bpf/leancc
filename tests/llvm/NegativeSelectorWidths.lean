import Solver.Llvm.Semantics

/-! Negative soundness tests for selector widths and signedness the other
negative suites do not pin together: a `switch` selector and case are read
as 64-bit words, a `cbr` condition as a 1-bit word, a `select` condition
as a 1-bit word, and a `ret` is masked to the declared return width. A
case written as the negative decimal of the high bit, a selector widened
past its declared type, or a condition read at the wrong width each
dispatches differently from the untampered form. Each rejection or
surprise is paired with the untampered dispatch at the same width. -/

open Klean.Llvm

private def empty : Rt := { mem := Mem.empty }

-- A `switch` compares 64-bit words: a constant selector `-1` reads as
-- `2 ^ 64 - 1`, so the case `-1` (also read as `2 ^ 64 - 1`) is taken
-- while the normalized `i32` case `4294967295` is a different word and
-- falls through. A parameter selector carries its supplied word
-- unmasked at the switch width, so the same argument word takes the
-- `4294967295` case but not the `-1` case.
#guard (match finish empty (.i 32) (.switch (.int 32 (-1)) "d" [⟨-1, "one"⟩]) with
  | some (.jump "one") => true | _ => false)
#guard (match finish empty (.i 32) (.switch (.int 32 (-1)) "d" [⟨4294967295, "one"⟩]) with
  | some (.jump "d") => true | _ => false)
private def swState (x : Word) : Rt :=
  entryState { name := "sw", params := [("x", .i 32)], ret := .i 32, blocks := [] } [x] { mem := Mem.empty }
#guard (match finish (swState 4294967295) (.i 32) (.switch (.arg 0) "d" [⟨-1, "one"⟩]) with
  | some (.jump "d") => true | _ => false)
#guard (match finish (swState 4294967295) (.i 32) (.switch (.arg 0) "d" [⟨4294967295, "one"⟩]) with
  | some (.jump "one") => true | _ => false)
-- The untampered word case takes its label, and a non-matching word
-- falls through: the dispatch is by word, not by sign.
#guard (match finish empty (.i 32) (.switch (.int 32 1) "d" [⟨1, "one"⟩]) with
  | some (.jump "one") => true | _ => false)
#guard (match finish empty (.i 32) (.switch (.int 32 2) "d" [⟨1, "one"⟩]) with
  | some (.jump "d") => true | _ => false)
-- A selector read from a register bound to `undef` is word 0 and takes
-- the zero case; a poison selector has no successor at all.
#guard (match finish empty (.i 32) (.switch .undef "d" [⟨0, "zero"⟩]) with
  | some (.jump "zero") => true | _ => false)
#guard (finish { empty with regs := [("s", .poison)] } (.i 32)
  (.switch (.reg "s") "d" [⟨0, "zero"⟩])).isNone

-- A `cbr` condition is read at width 1, so the word 2 is non-zero and
-- takes the true arm, while a word 0 takes the false arm. A poison
-- condition has no successor, and an unbound condition rejects.
#guard (match finish { empty with regs := [("c", .word 2)] } .void (.cbr (.reg "c") "a" "b") with
  | some (.jump "a") => true | _ => false)
#guard (match finish { empty with regs := [("c", .word 0)] } .void (.cbr (.reg "c") "a" "b") with
  | some (.jump "b") => true | _ => false)
#guard (finish { empty with regs := [("c", .poison)] } .void (.cbr (.reg "c") "a" "b")).isNone
#guard (finish empty .void (.cbr (.reg "missing") "a" "b")).isNone

-- A `select` condition is read at width 1, so the written constant is
-- masked before the choice: 3 reads as 1 and selects the true operand,
-- while 2 reads as 0 and selects the false one. A poison condition
-- binds poison (both operands must still be bound), and an unbound
-- condition rejects instead of defaulting to the false operand.
#guard (match applyInstr empty (some "r")
    (.select (.int 32 3) (.i 32) (.int 32 7) (.int 32 9)) with
  | some st => st.get "r" == some (.word 7) | none => false)
#guard (match applyInstr empty (some "r")
    (.select (.int 32 2) (.i 32) (.int 32 7) (.int 32 9)) with
  | some st => st.get "r" == some (.word 9) | none => false)
#guard (match applyInstr empty (some "r")
    (.select .poison (.i 32) (.int 32 7) (.int 32 9)) with
  | some st => st.get "r" == some .poison | none => false)
#guard (applyInstr empty (some "r")
  (.select (.reg "missing") (.i 32) (.int 32 7) (.int 32 9))).isNone
-- A poison condition with an unbound operand still rejects: the
-- operands must exist even when the choice between them is poison.
#guard (applyInstr empty (some "r")
  (.select .poison (.i 32) (.reg "missing") (.int 32 9))).isNone

-- A `ret` is masked to the declared return width: 3 reads back as 1 in
-- `i1` and 2 as 0, so the width of the declaration, not the width of
-- the written constant, decides the verdict.
private def retW1 (v : Val) : Fn :=
  { name := "retW1", params := [], ret := .i 1,
    blocks := [⟨"entry", [], .ret (some v)⟩] }
example : runEntry (retW1 (.int 32 3)) 1 [] = some 1 := by decide
example : runEntry (retW1 (.int 32 2)) 1 [] = some 0 := by decide
example : runEntry (retW1 (.int 1 1)) 1 [] = some 1 := by decide
-- `ret none` in an `i1` function is word 0, not a rejection.
private def retNone : Fn :=
  { name := "wn", params := [], ret := .i 1, blocks := [⟨"entry", [], .ret none⟩] }
example : runEntry retNone 1 [] = some 0 := by decide
-- Returning an unbound register rejects end to end.
example : runEntry (retW1 (.reg "missing")) 1 [] = none := by decide

-- End to end, a switch on a parameter word takes the case naming that
-- exact word: `4294967295` reaches the case block, while the case `-1`
-- (a different 64-bit word) falls through to the default block.
private def switchHigh (caseValue : Int) : Fn :=
  { name := "switchHigh", params := [("x", .i 32)], ret := .i 32, blocks := [
      ⟨"entry", [], .switch (.arg 0) "d" [⟨caseValue, "one"⟩]⟩,
      ⟨"d", [], .ret (some (.int 32 0))⟩,
      ⟨"one", [], .ret (some (.int 32 1))⟩] }
example : runEntry (switchHigh 4294967295) 3 [4294967295] = some 1 := by decide
example : runEntry (switchHigh (-1)) 3 [4294967295] = some 0 := by decide
example : runEntry (switchHigh 1) 3 [1] = some 1 := by decide
example : runEntry (switchHigh 1) 3 [2] = some 0 := by decide
