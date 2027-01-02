import Solver.Resource.Shared

/-!
# Checked summaries on a wrapping counter word

`Resource.sound` counts in `Nat` and marks a release or a requirement at zero
as failed. A machine counter is a fixed-width word: addition and subtraction
wrap and a release is not guarded. Saves, restores and constant writes act on
the same word. When the checked bound fits in the width,
every execution on the word is an execution of the checked counter.
-/

namespace Solver.Resource.Word
open Solver.Core Solver.Resource

variable {w : Nat}

structure State (w : Nat) where
  count : BitVec w
  stack : List Frame

/-- The moves of `Resource.Step` on a word, with no test of the counter. A saved
value is the number read from the word. A restore with nothing saved may leave
any word, so the theorems below have to exclude it. -/
inductive Step (t : Tree) : State w → State w → Prop where
  | acq {c f b n r v k} :
      Step t ⟨c, ⟨f, b, .acq n :: r, v⟩ :: k⟩ ⟨c + BitVec.ofNat w n, ⟨f, b, r, v⟩ :: k⟩
  | rel {c f b n r v k} :
      Step t ⟨c, ⟨f, b, .rel n :: r, v⟩ :: k⟩ ⟨c - BitVec.ofNat w n, ⟨f, b, r, v⟩ :: k⟩
  | need {c f b r v k} : Step t ⟨c, ⟨f, b, .need :: r, v⟩ :: k⟩ ⟨c, ⟨f, b, r, v⟩ :: k⟩
  | save {c f b r v k} :
      Step t ⟨c, ⟨f, b, .save :: r, v⟩ :: k⟩ ⟨c, ⟨f, b, r, some c.toNat⟩ :: k⟩
  | restore {c f b r v k} :
      Step t ⟨c, ⟨f, b, .restore :: r, some v⟩ :: k⟩ ⟨BitVec.ofNat w v, ⟨f, b, r, some v⟩ :: k⟩
  | restoreUnset {c c' f b r k} :
      Step t ⟨c, ⟨f, b, .restore :: r, none⟩ :: k⟩ ⟨c', ⟨f, b, r, none⟩ :: k⟩
  | set {c f b n r v k} :
      Step t ⟨c, ⟨f, b, .set n :: r, v⟩ :: k⟩ ⟨BitVec.ofNat w n, ⟨f, b, r, v⟩ :: k⟩
  | call {c f b r v k g G B} : t.lookup g = some G → G.blocks[0]? = some B →
      Step t ⟨c, ⟨f, b, .call g :: r, v⟩ :: k⟩ ⟨c, ⟨g, 0, B.acts, none⟩ :: ⟨f, b, r, v⟩ :: k⟩
  | jump {c f b v k j F B N} : t.lookup f = some F → F.blocks[b]? = some B → j ∈ B.succ →
      F.blocks[j]? = some N → Step t ⟨c, ⟨f, b, [], v⟩ :: k⟩ ⟨c, ⟨f, j, N.acts, v⟩ :: k⟩
  | ret {c f b v k F B} : t.lookup f = some F → F.blocks[b]? = some B → B.ret = true →
      Step t ⟨c, ⟨f, b, [], v⟩ :: k⟩ ⟨c, k⟩

inductive Steps (t : Tree) : State w → State w → Prop where
  | refl (s) : Steps t s s
  | tail {s u v} : Steps t s u → Step t u v → Steps t s v

/-- Each word move has a checked move from the same count and stack. If that
move does not fail and its count fits, the word holds its count. -/
theorem Step.mirror {t : Tree} {c c' : BitVec w} {k k' : List Frame}
    (step : Step t ⟨c, k⟩ ⟨c', k'⟩) (h : Nat) (eq : c = BitVec.ofNat w h)
    (small : h < 2 ^ w) :
    ∃ h' f', Resource.Step t ⟨h, false, k⟩ ⟨h', f', k'⟩ ∧
      (f' = false → c' = BitVec.ofNat w h') := by
  subst eq
  generalize before : (⟨BitVec.ofNat w h, k⟩ : State w) = s at step
  generalize after : (⟨c', k'⟩ : State w) = u at step
  cases step <;> simp only [State.mk.injEq] at before after <;>
    obtain ⟨rfl, rfl⟩ := before <;> obtain ⟨rfl, rfl⟩ := after
  case acq n r v k => exact ⟨h + n, false, .acq, fun _ => (BitVec.ofNat_add h n).symm⟩
  case rel f b n r v k =>
    by_cases le : n ≤ h
    · refine ⟨h - n, false, .rel le, fun _ => ?_⟩
      exact BitVec.ofNat_sub_ofNat_of_le h n (by omega) le
    · exact ⟨h, true, .relShort (by omega), nofun⟩
  case need =>
    cases h with
    | zero => exact ⟨0, true, .needZero, nofun⟩
    | succ h => exact ⟨h + 1, false, .need, fun _ => rfl⟩
  case save f b r v k =>
    refine ⟨h, false, ?_, fun _ => rfl⟩
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
    exact .save
  case restore f b r v k => exact ⟨v, false, .restore, fun _ => rfl⟩
  case restoreUnset => exact ⟨h, true, .restoreUnset, nofun⟩
  case set n r v k => exact ⟨n, false, .set, fun _ => rfl⟩
  case call hg hB => exact ⟨h, false, .call hg hB, fun _ => rfl⟩
  case jump hf hB hj hN => exact ⟨h, false, .jump hf hB hj hN, fun _ => rfl⟩
  case ret hf hB hr => exact ⟨h, false, .ret hf hB hr, fun _ => rfl⟩

/-- The word is the exact count of an execution of the checked counter. -/
def Tracks (t : Tree) (init : Resource.State) (s : State w) : Prop :=
  ∃ n, s.count = BitVec.ofNat w n ∧ n < 2 ^ w ∧ Resource.Steps t init ⟨n, false, s.stack⟩

theorem tracks (ok : check t = true) {f : Nat} {F : Fn} {B : Block} (hf : t.lookup f = some F)
    (hb : F.blocks[0]? = some B) {c₀ : Nat} (req : F.sum.req ≤ c₀)
    (fits : c₀ + F.sum.peak < 2 ^ w) {s : State w}
    (run : Steps t ⟨BitVec.ofNat w c₀, [⟨f, 0, B.acts, none⟩]⟩ s) :
    Tracks t (initial f B c₀) s := by
  induction run with
  | refl => exact ⟨c₀, rfl, by omega, .refl _⟩
  | tail _ step ih =>
    obtain ⟨n, count, small, checked⟩ := ih
    obtain ⟨n', failed, next, exact⟩ := step.mirror n count small
    have reached := checked.tail next
    have safe := Resource.sound ok hf hb req reached
    obtain rfl : failed = false := safe.noUnderflow
    have bound : n' ≤ c₀ + F.sum.peak := safe.bounded
    exact ⟨n', exact rfl, by omega, reached⟩

/-- The word never wraps: read as a number it satisfies the checked summary. -/
theorem sound (ok : check t = true) {f : Nat} {F : Fn} {B : Block} (hf : t.lookup f = some F)
    (hb : F.blocks[0]? = some B) {c₀ : Nat} (req : F.sum.req ≤ c₀)
    (fits : c₀ + F.sum.peak < 2 ^ w) {s : State w}
    (run : Steps t ⟨BitVec.ofNat w c₀, [⟨f, 0, B.acts, none⟩]⟩ s) :
    Safe F.sum c₀ ⟨s.count.toNat, false, s.stack⟩ := by
  obtain ⟨n, count, small, checked⟩ := tracks ok hf hb req fits run
  rw [count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  exact Resource.sound ok hf hb req checked

/-- The checked summary of `f` on a `w`-bit counter word, for every entry count
whose peak fits in the word. -/
def Verified (t : Tree) (w f : Nat) : Prop :=
  ∀ F B, t.lookup f = some F → F.blocks[0]? = some B → ∀ c₀, F.sum.req ≤ c₀ →
    c₀ + F.sum.peak < 2 ^ w → ∀ s : State w,
      Steps t ⟨BitVec.ofNat w c₀, [⟨f, 0, B.acts, none⟩]⟩ s →
        Safe F.sum c₀ ⟨s.count.toNat, false, s.stack⟩

theorem replay {t : Tree} (ok : check t = true) (w f : Nat) : Verified t w f :=
  fun _ _ hf hb _ req fits _ run => sound ok hf hb req fits run

section Shared

/-- One counter word and one call stack for each thread. -/
structure World (w : Nat) where
  count : BitVec w
  stacks : List (List Frame)

inductive SharedStep (t : Tree) : World w → World w → Prop where
  | thread {c c' k k'} (pre post : List (List Frame)) : Step t ⟨c, k⟩ ⟨c', k'⟩ →
      SharedStep t ⟨c, pre ++ k :: post⟩ ⟨c', pre ++ k' :: post⟩

inductive SharedSteps (t : Tree) : World w → World w → Prop where
  | refl (s) : SharedSteps t s s
  | tail {s u v} : SharedSteps t s u → SharedStep t u v → SharedSteps t s v

def start (w frame : Nat) (threads : List Shared.Thread) : World w :=
  ⟨BitVec.ofNat w (Shared.start frame threads).count, (Shared.start frame threads).stacks⟩

/-- The largest count that the threads and the unowned part can reach. -/
def limit (frame : Nat) (threads : List Shared.Thread) : Nat :=
  frame + (threads.map fun th => th.held + th.fn.sum.peak).sum

variable {t : Tree} {frame : Nat} {threads : List Shared.Thread}

def SharedTracks (t : Tree) (frame : Nat) (threads : List Shared.Thread) (s : World w) : Prop :=
  ∃ n, s.count = BitVec.ofNat w n ∧ n < 2 ^ w ∧
    Shared.Steps t (Shared.start frame threads) ⟨n, false, s.stacks⟩

theorem shared_tracks (ok : check t = true) (valid : ∀ th ∈ threads, th.Checked t)
    (fits : limit frame threads < 2 ^ w) {s : World w}
    (run : SharedSteps t (start w frame threads) s) : SharedTracks t frame threads s := by
  induction run with
  | refl =>
    have first := (Shared.sound_shared ok valid (.refl _ :
      Shared.Steps t (Shared.start frame threads) _)).bounded
    exact ⟨_, rfl, Nat.lt_of_le_of_lt first fits, .refl _⟩
  | tail _ step ih =>
    obtain ⟨n, count, small, checked⟩ := ih
    cases step with
    | thread pre post one =>
      obtain ⟨n', failed, next, exact⟩ := one.mirror n count small
      -- The checked move acts on the whole counter, as the shared step does.
      have reached := checked.tail (.thread pre post next)
      have safe := Shared.sound_shared ok valid reached
      obtain rfl : failed = false := safe.noUnderflow
      exact ⟨n', exact rfl, Nat.lt_of_le_of_lt safe.bounded fits, reached⟩

/-- No interleaving wraps the word, and the word read as a number satisfies the
shared counter's safety. -/
theorem sound_shared (ok : check t = true) (valid : ∀ th ∈ threads, th.Checked t)
    (fits : limit frame threads < 2 ^ w) {s : World w}
    (run : SharedSteps t (start w frame threads) s) :
    Shared.Safe frame threads ⟨s.count.toNat, false, s.stacks⟩ := by
  obtain ⟨n, count, small, checked⟩ := shared_tracks ok valid fits run
  rw [count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  exact Shared.sound_shared ok valid checked

end Shared

section Machine
variable {P : Platform} {t : Tree} {frame : Nat} {threads : List Shared.Thread}

def contract (read : MachineState P → World w) (frame : Nat)
    (threads : List Shared.Thread) : Contract P where
  pre m := read m = start w frame threads
  post m := Shared.Safe frame threads ⟨(read m).count.toNat, false, (read m).stacks⟩
  rely _ _ := True
  guarantee _ _ := True
  traceSafe _ := True

/-- The observation of the counter word and the stacks is a premise. One
machine step may correspond to no word step or to several. -/
def residual (t : Tree) (M : MachineSemantics P) (init : MachineState P)
    (read : MachineState P → World w) (frame : Nat) (threads : List Shared.Thread) :
    List Assumption :=
  [⟨"entry, call stacks, shares and counter word binding", .binaryBinding,
      read init = start w frame threads⟩,
   ⟨"atomic wrapping counter updates, control flow and excluded writers", .binaryBinding,
    ∀ m l m', Reachable M init m → M.step m l m' → SharedSteps t (read m) (read m')⟩]

private theorem SharedSteps.trans {s u v : World w} (a : SharedSteps t s u)
    (b : SharedSteps t u v) : SharedSteps t s v := by
  induction b with
  | refl => exact a
  | tail _ step ih => exact .tail ih step

theorem verified (ok : check t = true) (valid : ∀ th ∈ threads, th.Checked t)
    (fits : limit frame threads < 2 ^ w) (M : MachineSemantics P) (init : MachineState P)
    (read : MachineState P → World w)
    (ledger : AllAssumptionsHold (residual t M init read frame threads)) :
    ContractSatisfied M init (contract read frame threads) := by
  have first := ledger.1
  refine ⟨first, fun _ _ _ _ _ => trivial, ?_, fun _ _ _ => trivial⟩
  intro m reach
  have both : Reachable M init m ∧ SharedSteps t (start w frame threads) (read m) := by
    refine Reachable.invariant_induction (M := M) (init := init)
      (Inv := fun m => Reachable M init m ∧ SharedSteps t (start w frame threads) (read m))
      ⟨.refl _, by rw [first]; exact .refl _⟩ ?_ m reach
    intro a l b h step
    exact ⟨h.1.step step, h.2.trans (ledger.2.1 a l b h.1 step)⟩
  exact sound_shared ok valid fits both.2

end Machine
end Solver.Resource.Word
