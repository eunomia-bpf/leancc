import Lean
import Solver.Resource
import Solver.EndToEnd.LinkedInterleave
import Solver.EndToEnd.LinkedCounter

open Lean Solver.Certificate Solver.EndToEnd Solver.Resource

/-- Breadth-first search over proof bodies only. A type, import, or
registration in the axiom audit cannot introduce a witness edge. -/
private def witness (env : Environment) (root target : Name) : Elab.Command.CommandElabM (List Name) := do
  let mut queue := #[[root]]
  let mut seen : NameSet := (∅ : NameSet).insert root
  let mut cursor := 0
  while h : cursor < queue.size do
    let path := queue[cursor]
    cursor := cursor + 1
    let some (.thmInfo th) := env.find? path.head! | continue
    for child in th.value.getUsedConstants do
      if child == target then return (child :: path).reverse
      if !seen.contains child then
        seen := seen.insert child
        if let some (.thmInfo _) := env.find? child then
          queue := queue.push (child :: path)
  throwError "no proof dependency from {root} to {target}"

run_cmd do
  let env ← getEnv
  let ownership := [``Iris.BI.sep_mono_left, ``UPred.bupd_ownM_update]
  let moves := [``MoverLogic.thread_effect_reducible, ``MoverLogic.right_commute_state]
  let machine := [``Solver.Core.Reachable.invariant_induction]
  -- Check both the machine lift and the property-specific proof it uses.
  for (root, targets) in [
      (``LinkedCounter.closed, ownership ++ moves),
      (``LinkedCounter.Fast.replay,
        ``Solver.Certificate.CounterTransfer.transfer :: (ownership ++ moves)),
      (``PreemptionClosure.replay, ownership ++ machine),
      (``Solver.Resource.verified, ``Solver.Resource.sound :: machine),
      (``verifiedNet, ``soundNet :: machine),
      (``Correlated.verified_correlated, ``Correlated.sound_correlated :: machine),
      (``Nested.verified, ``Nested.sound :: machine),
      (``Shared.verified, ``Shared.sound_shared :: machine)] do
    for target in targets do
      let path ← witness env root target
      IO.println (String.intercalate " -> " (path.map toString))
