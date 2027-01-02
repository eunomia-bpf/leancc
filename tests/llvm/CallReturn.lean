import Solver.Flow.Dispatch

open Klean.Llvm Klean.Llvm.Effect Solver.Core Solver.Machine Solver.EndToEnd.Dispatch

/-- A call followed by a branch on a parameter. -/
def guarded : Fn :=
  { name := "guarded", params := [("c", .i 1)], ret := .void, blocks := [
      { label := "entry",
        body := [{ result := some "r",
                   body := .call { callee := .fn "external", args := [], ret := some (.i 32) } }],
        term := .cbr (.reg "c") "out" "out" },
      { label := "out", body := [], term := .ret none }] }

/-- The selector stays defined whatever the callee does. -/
theorem guarded_selector : VerifiedReturning guarded false :=
  verifiedReturning (facts := [("entry", ["c"])]) (by decide +kernel)

/-- Execution continues after the call, so the property covers the branch. -/
example {p : Platform} {d : DeviceSpec} {c : CpuId} (s : Hardware.System p d) (rt : Rt)
    (pc : (s.cpus c).control = .running ⟨guarded, guarded.blocks.head (by decide), rt⟩) :
    CallReturn c s .tau (setControl s c (resume ⟨guarded, guarded.blocks.head (by decide), rt⟩ [] rt)) :=
  .resume s s _ (some "r") _ [] rt pc rfl (by decide +kernel) (fun _ _ => rfl) rfl

/-- A branch on the returned value has no definedness argument. -/
def unguarded : Fn :=
  { guarded with blocks := [
      { label := "entry",
        body := [{ result := some "r",
                   body := .call { callee := .fn "external", args := [], ret := some (.i 1) } }],
        term := .cbr (.reg "r") "out" "out" },
      { label := "out", body := [], term := .ret none }] }

example : check unguarded [("entry", ["c"])] false = false := by decide +kernel
example : check unguarded [("entry", ["c", "r"])] false = false := by decide +kernel
