import Solver.Llvm.Semantics

/-! Negative soundness tests for the `phi` predecessor edge the other
negative suites do not pin: a `phi` reads only the incoming entry whose
label is the block actually arrived from (`Rt.pred`), evaluated in the
predecessor's register list. An entry for a *different* label, a `phi`
with no entry for the arriving label, a duplicate entry for the arriving
label (first match wins), and an unbound incoming register are each
rejected or misread in the only sound way — `none`, never a guessed
value from another edge. Each rejection is paired with the untampered
edge naming the arriving predecessor. -/

open Klean.Llvm

private def empty : Rt := { mem := Mem.empty }

-- The untampered edge: arriving from `body` reads the body incoming.
#guard (match applyInstr { empty with pred := "body", regs := [("next", .word 7)] }
    (some "i") (.phi (.i 32) [(.int 32 0, "entry"), (.reg "next", "body")]) with
  | some st => st.get "i" == some (.word 7) | none => false)
-- The same phi arriving from `entry` reads the entry incoming instead.
#guard (match applyInstr { empty with pred := "entry", regs := [("next", .word 7)] }
    (some "i") (.phi (.i 32) [(.int 32 0, "entry"), (.reg "next", "body")]) with
  | some st => st.get "i" == some (.word 0) | none => false)
-- Arriving from a label with no entry rejects: the other edge's value
-- is not a sound default, even when it is bound.
#guard (applyInstr { empty with pred := "other", regs := [("next", .word 7)] }
    (some "i") (.phi (.i 32) [(.int 32 0, "entry"), (.reg "next", "body")])).isNone
-- An entry naming the arriving label but an unbound register rejects.
#guard (applyInstr { empty with pred := "body", regs := [] }
    (some "i") (.phi (.i 32) [(.int 32 0, "entry"), (.reg "next", "body")])).isNone
-- A duplicate entry for the arriving label takes the first match, so
-- tampering the second entry does not move the result; the untampered
-- first entry is the one the replay reads.
#guard (match applyInstr { empty with pred := "body", regs := [] }
    (some "i") (.phi (.i 32) [(.int 32 9, "body"), (.int 32 3, "body")]) with
  | some st => st.get "i" == some (.word 9) | none => false)
-- A `phi` with no incoming at all rejects on every arrival.
#guard (applyInstr { empty with pred := "entry", regs := [] }
    (some "i") (.phi (.i 32) [])).isNone

-- End to end: a loop whose body edge is renamed to a label no block
-- uses never reaches `done` — the head phi has no entry for the
-- arriving predecessor, so the run rejects instead of looping on the
-- entry value. The untampered loop returns the bound.
private def renamed : Fn :=
  { name := "renamed", params := [("n", .i 32)], ret := .i 32, blocks := [
      ⟨"entry", [], .br "head"⟩,
      ⟨"head", [⟨some "i", .phi (.i 32) [(.int 32 0, "entry"), (.reg "next", "ghost")]⟩,
                ⟨some "c", .icmp .ult 32 (.reg "i") (.arg 0)⟩], .cbr (.reg "c") "body" "done"⟩,
      ⟨"body", [⟨some "next", .binop .add {} 32 (.reg "i") (.int 32 1)⟩], .br "head"⟩,
      ⟨"done", [], .ret (some (.reg "i"))⟩] }
example : runEntry renamed 20 [3] = none := by decide
private def untampered : Fn :=
  { name := "untampered", params := [("n", .i 32)], ret := .i 32, blocks := [
      ⟨"entry", [], .br "head"⟩,
      ⟨"head", [⟨some "i", .phi (.i 32) [(.int 32 0, "entry"), (.reg "next", "body")]⟩,
                ⟨some "c", .icmp .ult 32 (.reg "i") (.arg 0)⟩], .cbr (.reg "c") "body" "done"⟩,
      ⟨"body", [⟨some "next", .binop .add {} 32 (.reg "i") (.int 32 1)⟩], .br "head"⟩,
      ⟨"done", [], .ret (some (.reg "i"))⟩] }
example : runEntry untampered 20 [3] = some 3 := by decide
-- Swapping the two incoming values also swaps the meaning: the entry
-- edge now starts from the body register (unbound on first arrival),
-- so the run rejects instead of starting from 0.
private def swapped : Fn :=
  { name := "swapped", params := [("n", .i 32)], ret := .i 32, blocks := [
      ⟨"entry", [], .br "head"⟩,
      ⟨"head", [⟨some "i", .phi (.i 32) [(.reg "next", "entry"), (.int 32 0, "body")]⟩,
                ⟨some "c", .icmp .ult 32 (.reg "i") (.arg 0)⟩], .cbr (.reg "c") "body" "done"⟩,
      ⟨"body", [⟨some "next", .binop .add {} 32 (.reg "i") (.int 32 1)⟩], .br "head"⟩,
      ⟨"done", [], .ret (some (.reg "i"))⟩] }
example : runEntry swapped 20 [3] = none := by decide
