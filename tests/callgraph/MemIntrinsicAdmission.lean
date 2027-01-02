import Solver.CallGraph.Budget

/-! Neither call-graph checker admits a memory intrinsic as a call, whatever
sites and targets the caller declares for its name. -/
open Klean.Llvm Klean.Llvm.Effect Solver.CallGraph

example (img : ReadOnly.Image) (i : Nat) (r : Row) (dst : Option String) (a : Call) {n}
    (bytes : memCall a = some n) (external : localCall a = false) :
    ReadOnly.accepts img i r ⟨dst, .call a⟩ = false := by
  simp [ReadOnly.accepts, external, bytes]

example (g : Graph) (code : Budget.Code) (r : Row) (b : Budget.Entry) (dst : Option String)
    (a : Call) {n} (bytes : memCall a = some n) (external : localCall a = false) :
    Budget.stmtOK g code r b ⟨dst, .call a⟩ = false := by
  simp [Budget.stmtOK, external, bytes]
