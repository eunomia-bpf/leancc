import Solver.Resource

/-! Negative soundness tests for `restore` edges the other negative suites do
not pin: a second `save` overwrites the first, so a restore must land on the
second save's height and not the first; a restore after a release must still
land on the saved height, not on the release's height; and a successor
claiming the plain height after a save, or a `set` in place of a save,
is rejected. Each rejection is paired with the untampered case. -/

open Solver.Resource

private def line (sum : Summary) (acts : List Act) (heights : List Int) : Fn :=
  ⟨sum, [⟨acts, [], true, heights, [], []⟩]⟩

private def goodLock : Fn := line ⟨0, 1, [0], []⟩ [.acq 1, .rel 1] [0]

/-- Save at 0, acquire, save again at 1, then release and restore. The
second save replaces the first, so the restore lands on 1 and the function
reports a net delta of 1. -/
private def saveTwice (marked : List (Int × Int)) : Fn :=
  ⟨⟨0, 2, [1], []⟩, [⟨[.save, .acq 1, .save, .rel 1], [1], false, [0], [], []⟩,
    ⟨[.restore], [], true, [], marked, []⟩]⟩

-- The untampered arrival names present height 0 and saved height 1.
example : check (.fork 1 (.leaf 0 (saveTwice [(0, 1)])) (.leaf 1 goodLock)) = true := by decide
-- Claiming the first save's height 0 as the saved height is rejected:
-- the second save overwrote it.
example : check (.fork 1 (.leaf 0 (saveTwice [(0, 0)])) (.leaf 1 goodLock)) = false := by decide
-- A plain-height successor forgets the save entirely.
example : check (.fork 1 (.leaf 0 ⟨⟨0, 2, [1], []⟩,
    [⟨[.save, .acq 1, .save, .rel 1], [1], false, [0], [], []⟩,
     ⟨[.restore], [], true, [0], [], []⟩]⟩)
    (.leaf 1 goodLock)) = false := by decide

/-- Save at 0, acquire, release, then restore. The release does not move
the saved height, so the restore still lands on 0 and the delta is 0. -/
private def saveRelease (marked : List (Int × Int)) : Fn :=
  ⟨⟨0, 1, [0], []⟩, [⟨[.save, .acq 1, .rel 1], [1], false, [0], [], []⟩,
    ⟨[.restore], [], true, [], marked, []⟩]⟩

-- The untampered arrival names present height 0 and saved height 0.
example : check (.fork 1 (.leaf 0 (saveRelease [(0, 0)])) (.leaf 1 goodLock)) = true := by decide
-- Claiming the saved height was 1, the peak the release came from, is
-- rejected: the save happened before the acquisition.
example : check (.fork 1 (.leaf 0 (saveRelease [(0, 1)])) (.leaf 1 goodLock)) = false := by decide
-- Claiming the release itself as the saved height is rejected the same way.
example : check (.fork 1 (.leaf 0 (saveRelease [(1, 0)])) (.leaf 1 goodLock)) = false := by decide
-- The net-only checker tracks no saved heights, so even the untampered
-- save/restore shape is rejected there.
example : checkNet (.fork 1 (.leaf 0 (saveRelease [(0, 0)])) (.leaf 1 goodLock)) = false := by decide
