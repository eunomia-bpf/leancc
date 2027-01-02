import Solver.Resource

/-! Negative soundness tests for lock edges the other negative suites do
not pin: a call to a key the table does not hold, a successor block that
names the wrong arrival height, a `restore` with no `save` in the block,
and a `need` after releasing a written constant back to zero. Each
rejection is a kernel computation paired with the untampered case. -/

open Solver.Resource

private def line (sum : Summary) (acts : List Act) (heights : List Int) : Fn :=
  ⟨sum, [⟨acts, [], true, heights, [], []⟩]⟩

private def goodLock : Fn := line ⟨0, 1, [0], []⟩ [.acq 1, .rel 1] [0]

-- A call to a key the table does not hold has no summary to walk with:
-- the caller is rejected instead of treating the unknown callee as a
-- no-op that changes nothing.
example : check (.fork 1 (.leaf 0 (line ⟨0, 1, [0], []⟩ [.call 2] [0]))
    (.leaf 1 goodLock)) = false := by decide
-- The same call to a held key with a balanced summary is accepted.
example : check (.fork 1 (.leaf 0 (line ⟨0, 1, [0], []⟩ [.call 1] [0]))
    (.leaf 1 goodLock)) = true := by decide

-- A successor that lists arrival height 1 when the balanced block returns
-- to 0 is rejected: the edge must name the height the acts leave behind.
example : check (.fork 1 (.leaf 0 ⟨⟨0, 1, [0], []⟩,
    [⟨[.acq 1, .rel 1], [1], false, [0], [], []⟩, ⟨[], [], true, [1], [], []⟩]⟩)
    (.leaf 1 goodLock)) = false := by decide
-- The same successor naming the return height 0 is accepted.
example : check (.fork 1 (.leaf 0 ⟨⟨0, 1, [0], []⟩,
    [⟨[.acq 1, .rel 1], [1], false, [0], [], []⟩, ⟨[], [], true, [0], [], []⟩]⟩)
    (.leaf 1 goodLock)) = true := by decide

-- A `restore` with no `save` in the block has nothing to restore to.
example : check (.fork 1 (.leaf 0 (line ⟨0, 1, [0], []⟩ [.restore] [0]))
    (.leaf 1 goodLock)) = false := by decide
-- The same block with the `save` present restores to the entry height.
example : check (.fork 1 (.leaf 0 (line ⟨0, 1, [0], []⟩ [.save, .restore] [0]))
    (.leaf 1 goodLock)) = true := by decide

-- A `need` after releasing a written constant back to zero is rejected:
-- the written constant no longer covers the requirement.
example : check (.fork 1 (.leaf 0 (line ⟨0, 1, [], [0]⟩ [.set 1, .rel 1, .need] [0]))
    (.leaf 1 goodLock)) = false := by decide
-- The same `need` before the release is satisfied by the constant, and
-- the release then returns to constant 0.
example : check (.fork 1 (.leaf 0 (line ⟨0, 1, [], [0]⟩ [.set 1, .need, .rel 1] [0]))
    (.leaf 1 goodLock)) = true := by decide

-- Releasing two from entry needs a requirement of two: claiming one is
-- rejected even though the net delta is the same.
example : check (.fork 1 (.leaf 0 (line ⟨1, 0, [-2], []⟩ [.rel 2] [0]))
    (.leaf 1 goodLock)) = false := by decide
example : check (.fork 1 (.leaf 0 (line ⟨2, 0, [-2], []⟩ [.rel 2] [0]))
    (.leaf 1 goodLock)) = true := by decide
