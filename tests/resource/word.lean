import Solver.Resource.Word

/-! A nested acquisition on narrow counter words: it is exact when the checked
peak fits, and wraps to zero when it does not. -/

open Solver.Core Solver.Resource Solver.Resource.Word

def body : Block := ⟨[.acq 1, .acq 1, .rel 1, .rel 1], [], true, [0], [], []⟩
def nest : Fn := ⟨⟨0, 2, [0], []⟩, [body]⟩
def tree : Tree := .leaf 0 nest

theorem tree_checked : check tree = true := by decide

/-- Two bits hold the peak, so no execution wraps. -/
example (s : Word.State 2) (run : Word.Steps tree ⟨0, [⟨0, 0, body.acts, none⟩]⟩ s) :
    s.count.toNat ≤ 2 :=
  (Word.sound tree_checked (f := 0) (F := nest) (B := body) rfl rfl (c₀ := 0) (by decide)
    (by decide) run).bounded

def thread : Shared.Thread := ⟨0, nest, body, 0⟩

theorem valid : ∀ th ∈ [thread, thread], th.Checked tree := by
  intro th mem
  simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at mem
  subst mem
  exact ⟨rfl, rfl, by decide, .whole (by decide) _⟩

/-- Two threads reach at most four units: three bits hold every interleaving. -/
example (s : Word.World 3) (run : Word.SharedSteps tree (Word.start 3 0 [thread, thread]) s) :
    s.count.toNat ≤ 4 :=
  (Word.sound_shared tree_checked valid (by decide) run).bounded

/-- On one bit the second acquisition wraps the word to zero, so a reader of the
counter would see nothing held. The checked peak is 2, which does not fit. -/
example : Word.Steps (w := 1) tree ⟨0, [⟨0, 0, body.acts, none⟩]⟩ ⟨0, [⟨0, 0, [.rel 1, .rel 1], none⟩]⟩ :=
  .tail (.tail (.refl _) (.acq (c := 0) (n := 1))) (.acq (c := 1) (n := 1))

example : ¬ nest.sum.peak < 2 ^ 1 := by decide

/-! The shared bound is strict. Two threads that each hold one unit and acquire
one more need the value 4, which two bits do not hold. -/

def once : Block := ⟨[.acq 1, .rel 1], [], true, [0], [], []⟩
def one : Fn := ⟨⟨0, 1, [0], []⟩, [once]⟩
def holder : Shared.Thread := ⟨0, one, once, 1⟩
def held (rest : List Act) : List Frame := [⟨0, 0, rest, none⟩]

example : check (.leaf 0 one) = true := by decide

/-- Each thread fits in two bits alone, and the sum of both does not. -/
example : limit 0 [holder] < 2 ^ 2 ∧ ¬ limit 0 [holder, holder] < 2 ^ 2 := by decide

/-- The second acquisition wraps the word of four units to zero. -/
example : SharedSteps (w := 2) (.leaf 0 one) (start 2 0 [holder, holder])
    ⟨0, [held [.rel 1], held [.rel 1]]⟩ :=
  .tail (.tail (.refl _) (.thread [] [held once.acts] (.acq (c := 2) (n := 1))))
    (.thread [held [.rel 1]] [] (.acq (c := 3) (n := 1)))

/-! One tree may hold functions that a thread cannot share. Locality is checked
on a call-closed set of functions that holds the root. -/

namespace Mixed

def returns (acts : List Act) : Block := ⟨acts, [], true, [0], [], []⟩
def root : Block := returns [.call 1]
def caller : Fn := ⟨⟨0, 1, [0], []⟩, [root]⟩
def pair : Fn := ⟨⟨0, 1, [0], []⟩, [returns [.acq 1, .rel 1]]⟩
def saver : Fn := ⟨⟨0, 1, [0], []⟩, [returns [.save, .acq 1, .restore]]⟩
/-- Calls `saver` directly. -/
def direct : Fn := ⟨⟨0, 1, [0], []⟩, [returns [.call 2]]⟩
/-- Reaches `saver` through `direct`. -/
def indirect : Fn := ⟨⟨0, 1, [0], []⟩, [returns [.call 3]]⟩
/-- Local actions, with a summary that claims a constant outcome. -/
def constant : Fn := ⟨⟨0, 1, [0], [0]⟩, [returns [.acq 1, .rel 1]]⟩

def mixed : Tree :=
  .fork 3 (.fork 1 (.leaf 0 caller) (.fork 2 (.leaf 1 pair) (.leaf 2 saver)))
    (.fork 4 (.leaf 3 direct) (.fork 5 (.leaf 4 indirect) (.leaf 5 constant)))

theorem mixed_checked : check mixed = true := by decide

example : Shared.localGraph mixed = false := by decide

def thread : Shared.Thread := ⟨0, caller, root, 0⟩

theorem valid : ∀ th ∈ [thread, thread], th.Checked mixed := by
  intro th mem
  simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at mem
  subst mem
  exact ⟨rfl, rfl, by decide, .ofSet (ids := [0, 1]) (by decide) (by decide)⟩

example (s : Word.World 2)
    (run : Word.SharedSteps mixed (Word.start 2 0 [thread, thread]) s) : s.count.toNat ≤ 2 :=
  (Word.sound_shared mixed_checked valid (by decide) run).bounded

/-- The set need not be minimal. -/
example : Shared.localSet mixed [0, 1] = true ∧ Shared.localSet mixed [1, 0, 1] = true := by
  decide

/-- A callee or the root left out, and a function that the tree does not hold. -/
example : Shared.localSet mixed [0] = false ∧ 0 ∉ [1] ∧ Shared.localSet mixed [0, 1, 9] = false := by
  decide

/-- The function with save and restore, then direct and transitive calls to it. -/
example : Shared.localSet mixed [2] = false ∧ Shared.localSet mixed [3, 2] = false ∧
    Shared.localSet mixed [4, 3, 2] = false := by decide

example : Shared.localSet mixed [5] = false := by decide

end Mixed
