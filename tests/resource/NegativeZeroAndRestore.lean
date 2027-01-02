import Solver.Resource

/-! Negative soundness tests for zero-amount lock operations, repeated
`save`/`restore`, a `restore` with no preceding `save`, a release past a
`set` constant, and successor arrivals claimed after an acquisition. Each
rejection is a kernel computation paired with the untampered case, so a
false verdict is attributable to the tampered amount, save order or
arrival, not to a wholesale refusal of the function shape. -/

open Solver.Resource

private def line (sum : Summary) (acts : List Act) (heights : List Int) : Fn :=
  ⟨sum, [⟨acts, [], true, heights, [], []⟩]⟩

private def goodLock : Fn := line ⟨0, 1, [0], []⟩ [.acq 1, .rel 1] [0]

-- A zero-amount acquire/release is a no-op: accepted only with peak 0 and
-- a net delta of 0. Claiming a net change from a zero-amount operation is
-- rejected, in either direction.
example : check (.fork 1 (.leaf 0 (line ⟨0, 0, [0], []⟩ [.acq 0, .rel 0] [0]))
    (.leaf 1 goodLock)) = true := by decide
example : check (.fork 1 (.leaf 0 (line ⟨0, 1, [1], []⟩ [.acq 0] [0]))
    (.leaf 1 goodLock)) = false := by decide
example : check (.fork 1 (.leaf 0 (line ⟨0, 0, [-1], []⟩ [.rel 0] [0]))
    (.leaf 1 goodLock)) = false := by decide
example : checkNet (.fork 1 (.leaf 0 (line ⟨0, 0, [1], []⟩ [.acq 0] [0]))
    (.leaf 1 goodLock)) = false := by decide

-- A second `save` overwrites the first: after two acquisitions the
-- restore returns to the second save, at height 1, not to the entry
-- height 0. Claiming either other outcome, or a peak below the second
-- acquisition, is rejected.
private def saveTwice (sum : Summary) : Fn :=
  ⟨sum, [⟨[.save, .acq 1, .save, .acq 1, .restore], [], true, [0], [], []⟩]⟩

example : check (.fork 1 (.leaf 0 (saveTwice ⟨0, 2, [1], []⟩))
    (.leaf 1 goodLock)) = true := by decide
example : check (.fork 1 (.leaf 0 (saveTwice ⟨0, 2, [0], []⟩))
    (.leaf 1 goodLock)) = false := by decide
example : check (.fork 1 (.leaf 0 (saveTwice ⟨0, 2, [2], []⟩))
    (.leaf 1 goodLock)) = false := by decide
example : check (.fork 1 (.leaf 0 (saveTwice ⟨0, 1, [1], []⟩))
    (.leaf 1 goodLock)) = false := by decide

-- `restore` is idempotent, not a re-save: restoring twice returns to the
-- saved height 0, so claiming the height after the acquisition is
-- rejected.
example : check (.fork 1 (.leaf 0 (line ⟨0, 1, [0], []⟩
    [.save, .acq 1, .restore, .restore] [0])) (.leaf 1 goodLock)) = true := by decide
example : check (.fork 1 (.leaf 0 (line ⟨0, 1, [1], []⟩
    [.save, .acq 1, .restore, .restore] [0])) (.leaf 1 goodLock)) = false := by decide

-- A `restore` with no preceding `save` is rejected outright, by both
-- checkers; the save/restore pair that precedes it is accepted.
example : check (.fork 1 (.leaf 0 (line ⟨0, 0, [0], []⟩ [.restore] [0]))
    (.leaf 1 goodLock)) = false := by decide
example : checkNet (.fork 1 (.leaf 0 (line ⟨0, 0, [0], []⟩ [.restore] [0]))
    (.leaf 1 goodLock)) = false := by decide
example : check (.fork 1 (.leaf 0 (line ⟨0, 0, [0], []⟩ [.save, .restore] [0]))
    (.leaf 1 goodLock)) = true := by decide

-- Releasing more than a `set` constant wrote is rejected, even though the
-- truncated outcome would coincide with the honest release.
example : check (.fork 1 (.leaf 0 (line ⟨0, 1, [], [0]⟩ [.set 1, .rel 1] [0]))
    (.leaf 1 goodLock)) = true := by decide
example : check (.fork 1 (.leaf 0 (line ⟨0, 0, [], [0]⟩ [.set 1, .rel 2] [0]))
    (.leaf 1 goodLock)) = false := by decide

/-- Acquire in the entry block, release in the successor. The successor
must arrive at height 1 and must actually release. -/
private def acquireThenRelease (succHeights : List Int) (succActs : List Act)
    (succ : List Nat) : Fn :=
  ⟨⟨0, 1, [0], []⟩, [⟨[.acq 1], succ, false, [0], [], []⟩,
    ⟨succActs, [], true, succHeights, [], []⟩]⟩

example : check (.fork 1 (.leaf 0 (acquireThenRelease [1] [.rel 1] [1]))
    (.leaf 1 goodLock)) = true := by decide
-- The successor claiming the entry height, or no arrival at all, misses
-- the height the acquisition leaves behind.
example : check (.fork 1 (.leaf 0 (acquireThenRelease [0] [.rel 1] [1]))
    (.leaf 1 goodLock)) = false := by decide
example : check (.fork 1 (.leaf 0 (acquireThenRelease [] [.rel 1] [1]))
    (.leaf 1 goodLock)) = false := by decide
-- Arriving at 1 but not releasing leaves the delta unclaimed.
example : check (.fork 1 (.leaf 0 (acquireThenRelease [1] [] [1]))
    (.leaf 1 goodLock)) = false := by decide
-- Pointing at the entry block instead of the successor is rejected.
example : check (.fork 1 (.leaf 0 (acquireThenRelease [1] [.rel 1] [0]))
    (.leaf 1 goodLock)) = false := by decide
