import Solver.Resource

/-! Negative soundness tests for `set` and `restore` the lock suite does
not pin: a `set` to a constant that a `need` then requires, a restore
that lands on a height the summary does not return, and a restore with
no preceding save. Each rejection is paired with the untampered form
whose constant, successor, or save makes the walk succeed. -/

open Solver.Resource

private def line (sum : Summary) (acts : List Act) (heights : List Int) : Fn :=
  ⟨sum, [⟨acts, [], true, heights, [], []⟩]⟩

private def goodLock : Fn := line ⟨0, 1, [0], []⟩ [.acq 1, .rel 1] [0]

-- A `set` to 1 makes the following `need` admissible (the height is
-- positive), and a `set` to 0 makes it fail: the constant is what the
-- requirement reads, not the entry height.
example : check (.fork 1 (.leaf 0 (line ⟨0, 1, [0], [1]⟩ [.set 1, .need] [0]))
    (.leaf 1 goodLock)) = true := by decide
example : check (.fork 1 (.leaf 0 (line ⟨0, 1, [0], []⟩ [.set 0, .need] [0]))
    (.leaf 1 goodLock)) = false := by decide
-- A `set` above the peak is rejected even when the entry height fits.
example : check (.fork 1 (.leaf 0 (line ⟨0, 1, [0], []⟩ [.set 2] [0]))
    (.leaf 1 goodLock)) = false := by decide

/-- Save at height 0, acquire once, then restore: the successor must
arrive at the saved height 0, not at the acquired height 1. -/
private def saveRestore (marked : List (Int × Int)) : Fn :=
  ⟨⟨0, 1, [0], []⟩, [⟨[.save, .acq 1, .restore], [1], false, [0], [], []⟩,
    ⟨[], [], true, [], marked, []⟩]⟩

-- The untampered restore arrives at (0, 0): present height 0, saved 0.
example : check (.fork 1 (.leaf 0 (saveRestore [(0, 0)])) (.leaf 1 goodLock)) = true := by decide
-- Claiming the restore landed at the acquired height 1 is rejected.
example : check (.fork 1 (.leaf 0 (saveRestore [(1, 0)])) (.leaf 1 goodLock)) = false := by decide
-- Claiming the saved height was 1 (after the acquisition) is rejected.
example : check (.fork 1 (.leaf 0 (saveRestore [(0, 1)])) (.leaf 1 goodLock)) = false := by decide

-- A restore with no preceding save has no saved height: the walk fails
-- even though the entry height fits the summary.
private def restoreOnly : Fn :=
  ⟨⟨0, 1, [0], []⟩, [⟨[.restore], [], true, [0], [], []⟩]⟩
example : check (.fork 1 (.leaf 0 restoreOnly) (.leaf 1 goodLock)) = false := by decide
-- The same block with a save first is accepted, so the rejection is
-- attributable to the missing save.
private def saveRestoreOnly : Fn :=
  ⟨⟨0, 1, [0], []⟩, [⟨[.save, .restore], [], true, [0], [], []⟩]⟩
example : check (.fork 1 (.leaf 0 saveRestoreOnly) (.leaf 1 goodLock)) = true := by decide

-- A `set` to a constant the summary does not return is rejected at the
-- block end, even though the constant fits the peak.
example : check (.fork 1 (.leaf 0 (line ⟨0, 1, [0], []⟩ [.set 1] [0]))
    (.leaf 1 goodLock)) = false := by decide
-- A `set` to a constant the summary returns is accepted.
example : check (.fork 1 (.leaf 0 (line ⟨0, 1, [0], [0]⟩ [.set 0] [0]))
    (.leaf 1 goodLock)) = true := by decide
