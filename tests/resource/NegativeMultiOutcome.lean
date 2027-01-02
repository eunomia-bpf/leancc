import Solver.Resource

/-! Negative soundness tests for callees with several outcomes that the
other resource suites do not pin: a callee whose summary lists two
net deltas, or a constant final value instead of a delta, must be
checked against *every* outcome the callee can return. A caller
naming only one of the deltas, or naming a delta where the callee
fixes a constant, is rejected even though the named outcome is a real
one. Each rejection is paired with the caller naming every outcome,
and with the net-only checker where it drops the height bound but not
the outcome list. -/

open Solver.Resource

private def line (sum : Summary) (acts : List Act) (heights : List Int) : Fn :=
  ⟨sum, [⟨acts, [], true, heights, [], []⟩]⟩

private def goodLock : Fn := line ⟨0, 1, [0], []⟩ [.acq 1, .rel 1] [0]

-- A callee that may return with net 0 or +1: the caller must admit
-- both, since either may happen at the call.
private def multiCallee : Fn := line ⟨0, 1, [0, 1], []⟩ [.acq 1, .rel 1] [0]
private def callerMulti (deltas : List Int) : Fn := line ⟨0, 1, deltas, []⟩ [.call 1] [0]
example : check (.fork 1 (.leaf 0 (callerMulti [0, 1])) (.leaf 1 multiCallee)) = true
    := by decide
example : check (.fork 1 (.leaf 0 (callerMulti [0])) (.leaf 1 multiCallee)) = false
    := by decide
example : check (.fork 1 (.leaf 0 (callerMulti [1])) (.leaf 1 multiCallee)) = false
    := by decide
example : check (.fork 1 (.leaf 0 (callerMulti [])) (.leaf 1 multiCallee)) = false
    := by decide
-- The net-only checker drops the peak bound, not the outcome list:
-- it accepts the full list and rejects each partial one.
example : checkNet (.fork 1 (.leaf 0 (callerMulti [0, 1])) (.leaf 1 multiCallee)) = true
    := by decide
example : checkNet (.fork 1 (.leaf 0 (callerMulti [0])) (.leaf 1 multiCallee)) = false
    := by decide
example : checkNet (.fork 1 (.leaf 0 (callerMulti [1])) (.leaf 1 multiCallee)) = false
    := by decide

-- A callee that fixes the counter to 2 returns a constant, not a
-- delta: the caller must list it in `consts`, and the net-only
-- checker, which tracks no constants, rejects even the honest caller.
private def constCallee : Fn := line ⟨0, 2, [], [2]⟩ [.set 2] [0]
private def callerConst (deltas : List Int) (consts : List Nat) : Fn :=
  ⟨⟨0, 2, deltas, consts⟩, [⟨[.call 1], [], true, [0], [], []⟩]⟩
example : check (.fork 1 (.leaf 0 (callerConst [] [2])) (.leaf 1 constCallee)) = true
    := by decide
-- Naming a delta where the callee fixes a constant is rejected.
example : check (.fork 1 (.leaf 0 (callerConst [0] [])) (.leaf 1 constCallee)) = false
    := by decide
-- Naming the wrong constant is rejected.
example : check (.fork 1 (.leaf 0 (callerConst [] [1])) (.leaf 1 constCallee)) = false
    := by decide
example : check (.fork 1 (.leaf 0 (callerConst [] [])) (.leaf 1 constCallee)) = false
    := by decide
example : checkNet (.fork 1 (.leaf 0 (callerConst [] [2])) (.leaf 1 constCallee)) = false
    := by decide

-- A call to a function the tree does not hold is rejected, not
-- skipped, by both checkers: the callee summary is a lookup, not a
-- default.
example : check (.fork 1 (.leaf 0 (line ⟨0, 1, [0], []⟩ [.call 9] [0]))
    (.leaf 1 goodLock)) = false := by decide
example : checkNet (.fork 1 (.leaf 0 (line ⟨0, 1, [0], []⟩ [.call 9] [0]))
    (.leaf 1 goodLock)) = false := by decide
-- A key placed on the wrong side of the pivot is unreachable, so a
-- call to it rejects even though the function is in the tree.
example : check (.fork 1 (.leaf 1 (line ⟨0, 1, [0], []⟩ [.call 1] [0]))
    (.leaf 0 goodLock)) = false := by decide
