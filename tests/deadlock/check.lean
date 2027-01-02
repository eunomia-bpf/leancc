import Solver.Machine.Interrupt

/-! Lock-order and handler-inversion examples. -/
namespace DeadlockTest
open Solver.EndToEnd.Deadlock

/-- Two agents taking two locks in opposite orders. -/
def crossed : Graph Bool Bool where
  holds a l := l = a
  waits a l := l = !a

theorem crossed_deadlocked : Deadlocked crossed :=
  ⟨[false, true], by simp, by simp [crossed]⟩

theorem crossed_unrankable (rank : Bool → Nat) : ¬ Ordered crossed rank :=
  fun ordered => ordered.not_deadlocked crossed_deadlocked

example : check (fun n : Nat => n) [(0, 1), (1, 2), (0, 2)] = true := by decide
example : check (fun n : Nat => n) [(0, 1), (1, 0)] = false := by decide

/-- The base context holds lock `()` and a handler on the same processor spins on it. -/
def spin : Graph (Nat × Nat) Unit where
  holds a _ := a = (0, 0)
  waits a _ := a = (0, 1)

example : Deadlocked (frames spin fun _ => 1) :=
  inversion_deadlocked (c := 0) (d := 0) (k := 1) (l := ()) spin _ rfl rfl
    (by decide) (by decide)

/-- With delivery excluded while the lock is held, the depth stays zero and
the same locking is accepted. -/
def masked : Graph (Nat × Nat) Unit where
  holds a _ := a = (0, 0)
  waits a _ := a = (1, 0)

example : Nesting masked (fun _ => 0) (fun _ => 0) (fun _ _ => 0) where
  order a _ _ held wants := by
    simp only [masked] at held wants
    exact absurd (held.symm.trans wants) (by decide)
  levels _ _ _ _ below := absurd below (Nat.not_lt_zero _)
  held _ _ _ _ below := absurd below (Nat.not_lt_zero _)
  awaited _ _ _ _ _ above within := absurd (Nat.lt_of_lt_of_le above within) (Nat.not_lt_zero _)

end DeadlockTest
