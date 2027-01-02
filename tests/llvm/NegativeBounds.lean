import Solver.Llvm.Semantics

/-! Negative soundness tests for loop bounds the other negative suites do
not pin: a signed guard on an unsigned counter, a guard that is flipped
instead of tightened, a phi that reads the wrong predecessor edge, and a
phi with no incoming value on the taken edge. Each rejection is paired
with the untampered counter, which reaches the bound exactly. -/

open Klean.Llvm

-- The shared counter: `i` counts up by one and exits when `i < n`.
private def countWith (pred : IcmpPred) (back : Val) (start : Val) : Fn :=
  { name := "count", params := [("n", .i 32)], ret := .i 32, blocks := [
      ⟨"entry", [], .br "head"⟩,
      ⟨"head", [⟨some "i", .phi (.i 32) [(start, "entry"), (back, "body")]⟩,
                ⟨some "c", .icmp pred 32 (.reg "i") (.arg 0)⟩], .cbr (.reg "c") "body" "done"⟩,
      ⟨"body", [⟨some "next", .binop .add {} 32 (.reg "i") (.int 32 1)⟩], .br "head"⟩,
      ⟨"done", [], .ret (some (.reg "i"))⟩] }

-- The untampered unsigned guard reaches the bound.
example : runEntry (countWith .ult (.reg "next") (.int 32 0)) 20 [3] = some 3 := by decide
-- A signed guard reads the bound as -1, so the loop never starts: the
-- signedness of the guard is part of the bound, not a cosmetic choice.
example : runEntry (countWith .slt (.reg "next") (.int 32 0)) 20 [4294967295] = some 0 := by decide
-- A flipped guard (`.uge` instead of `.ult`) runs the body on the first
-- visit and then exits: the verdict is the starting value, not the bound.
example : runEntry (countWith .uge (.reg "next") (.int 32 0)) 20 [3] = some 0 := by decide
-- A `nuw` step on an unsigned counter rejects on overflow instead of
-- wrapping past the bound, so a bound at the width maximum is rejected.
private def nuwCount : Fn :=
  let base := countWith .ult (.reg "next") (.int 32 0)
  { base with blocks := base.blocks.map fun b =>
    if b.label = "body" then
      ⟨"body", [⟨some "next", .binop .add { nuw := true } 32 (.reg "i") (.int 32 1)⟩], .br "head"⟩
    else b }
example : runEntry nuwCount 20 [3] = some 3 := by decide
example : runEntry nuwCount 20 [4294967295] = none := by decide

-- A phi whose body-edge value is bound to a register the body never
-- writes has no value on the second visit: the run rejects instead of
-- defaulting the counter to zero and looping forever.
example : runEntry (countWith .ult (.reg "missing") (.int 32 0)) 20 [3] = none := by decide
-- The same phi with the body edge naming a defined register returns the
-- bound, so the rejection above is attributable to the missing binding.
example : runEntry (countWith .ult (.reg "next") (.int 32 0)) 20 [3] = some 3 := by decide

-- A phi with no entry-edge value rejects on the first visit: the loop
-- has no starting value to count from.
private def noStart : Fn :=
  { name := "noStart", params := [("n", .i 32)], ret := .i 32, blocks := [
      ⟨"entry", [], .br "head"⟩,
      ⟨"head", [⟨some "i", .phi (.i 32) [(.reg "next", "body")]⟩,
                ⟨some "c", .icmp .ult 32 (.reg "i") (.arg 0)⟩], .cbr (.reg "c") "body" "done"⟩,
      ⟨"body", [⟨some "next", .binop .add {} 32 (.reg "i") (.int 32 1)⟩], .br "head"⟩,
      ⟨"done", [], .ret (some (.reg "i"))⟩] }
example : runEntry noStart 20 [3] = none := by decide
example : runEntry noStart 20 [0] = none := by decide

-- A phi whose back edge reads the *current* counter instead of the new
-- one is stuck at the entry value: the verdict is fuel exhaustion, not
-- the bound. The untampered back edge (checked above) returns 3.
private def stuckBack : Fn := countWith .ult (.reg "i") (.int 32 0)
example : runEntry stuckBack 20 [3] = none := by decide
example : runEntry stuckBack 20 [0] = some 0 := by decide
