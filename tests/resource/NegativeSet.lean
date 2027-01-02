import Solver.Resource

/-! Negative soundness tests for `set` constants the other negative suites do
not pin: the peak and the release requirement are checked against the
constant the `set` wrote, not against entry-relative heights, and a constant
outcome is not interchangeable with a net delta. Each rejection is a kernel
computation paired with the untampered case. -/

open Solver.Resource

private def line (sum : Summary) (acts : List Act) (heights : List Int) : Fn :=
  ⟨sum, [⟨acts, [], true, heights, [], []⟩]⟩

private def goodLock : Fn := line ⟨0, 1, [0], []⟩ [.acq 1, .rel 1] [0]

-- `set 2, rel 2` returns to the constant 0, and the peak must cover the
-- constant itself: peak 2 accepts, peak 1 rejects.
example : check (.fork 1 (.leaf 0 (line ⟨0, 2, [], [0]⟩ [.set 2, .rel 2] [0]))
    (.leaf 1 goodLock)) = true := by decide
example : check (.fork 1 (.leaf 0 (line ⟨0, 1, [], [0]⟩ [.set 2, .rel 2] [0]))
    (.leaf 1 goodLock)) = false := by decide
-- Claiming the constant written by the `set` as the outcome ignores the
-- release that followed it.
example : check (.fork 1 (.leaf 0 (line ⟨0, 2, [], [2]⟩ [.set 2, .rel 2] [0]))
    (.leaf 1 goodLock)) = false := by decide
-- Releasing more than the written constant is rejected even though the
-- resulting delta would look balanced from entry.
example : check (.fork 1 (.leaf 0 (line ⟨0, 2, [], [0]⟩ [.set 2, .rel 3] [0]))
    (.leaf 1 goodLock)) = false := by decide
-- A partial release returns to the remaining constant.
example : check (.fork 1 (.leaf 0 (line ⟨0, 2, [], [1]⟩ [.set 2, .rel 1] [0]))
    (.leaf 1 goodLock)) = true := by decide
-- A constant outcome is not a net delta: naming the same value in
-- `deltas` where the `set` fixed a constant is rejected.
example : check (.fork 1 (.leaf 0 (line ⟨0, 1, [0], []⟩ [.set 1, .rel 1] [0]))
    (.leaf 1 goodLock)) = false := by decide

-- `set 1, acq 1` peaks at 2, the constant plus the acquisition: a peak of
-- 2 accepts, a peak of 1 rejects even though the entry-relative peak
-- would only need to cover the acquisition.
example : check (.fork 1 (.leaf 0 (line ⟨0, 2, [], [2]⟩ [.set 1, .acq 1] [0]))
    (.leaf 1 goodLock)) = true := by decide
example : check (.fork 1 (.leaf 0 (line ⟨0, 1, [], [2]⟩ [.set 1, .acq 1] [0]))
    (.leaf 1 goodLock)) = false := by decide
-- `set 1, acq 1, rel 1` returns to the written constant.
example : check (.fork 1 (.leaf 0 (line ⟨0, 2, [], [1]⟩ [.set 1, .acq 1, .rel 1] [0]))
    (.leaf 1 goodLock)) = true := by decide
example : check (.fork 1 (.leaf 0 (line ⟨0, 2, [], [0]⟩ [.set 1, .acq 1, .rel 1] [0]))
    (.leaf 1 goodLock)) = false := by decide

-- A call after a `set` must fit its peak on top of the constant: the
-- callee's peak of 1 over the constant 1 needs a total peak of 2.
example : check (.fork 1 (.leaf 0 (line ⟨0, 2, [], [1]⟩ [.set 1, .call 1] [0]))
    (.leaf 1 goodLock)) = true := by decide
example : check (.fork 1 (.leaf 0 (line ⟨0, 1, [], [1]⟩ [.set 1, .call 1] [0]))
    (.leaf 1 goodLock)) = false := by decide

-- `set 1, save, rel 1, restore` returns to the saved constant 1, not to
-- the constant 0 the release left behind.
example : check (.fork 1 (.leaf 0 (line ⟨0, 1, [], [1]⟩ [.set 1, .save, .rel 1, .restore] [0]))
    (.leaf 1 goodLock)) = true := by decide
example : check (.fork 1 (.leaf 0 (line ⟨0, 1, [], [0]⟩ [.set 1, .save, .rel 1, .restore] [0]))
    (.leaf 1 goodLock)) = false := by decide
