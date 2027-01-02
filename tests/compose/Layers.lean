import Solver.Core.Order

/-! Two layers in one theorem. A counter is proved even on a specification
machine that adds two in one step. The implementation takes two instructions
through a scratch cell. A second agent is proved directly on the concrete
machine. Neither proof inspects the other component. -/
namespace LayersTest
open Solver.Core Solver.EndToEnd.RelyGuarantee

def platform (memory : Type) : Platform where
  archId := .custom "layers"
  memoryModel := .sc
  ArchState := Unit
  ControlState := Unit
  TlbState := Unit
  PendingState := Unit
  MemoryState := memory
  DeviceState := Unit
  IrqState := Unit
  IommuState := Unit
  BusState := Unit

def state {memory : Type} (m : memory) : MachineState (platform memory) :=
  ⟨fun _ => ⟨(), (), (), ()⟩, fun _ => 0, m, fun _ => (), (), (), ()⟩

/-! ### Specification layer -/

def value (u : MachineState (platform Nat)) : Nat := u.memorySys

def spec : MachineSemantics (platform Nat) where
  step u _ v := v = state (value u + 2)

def counter : Component spec (state 0) where
  inv u := value u % 2 = 0
  owns _ _ _ := True
  rely u v := value v = value u
  guarantee u v := value v = value u + 2
  start := rfl
  local_step u _ v held step _ := by
    have next : v = state (value u + 2) := step
    subst v
    refine ⟨rfl, ?_⟩
    change (value u + 2) % 2 = 0
    omega
  stable _ _ held same := by
    rw [same]
    exact held

/-! ### Implementation layer -/

structure Mem where
  count : Nat
  scratch : Option Nat
  other : Nat

abbrev S := MachineState (platform Mem)
def mem (s : S) : Mem := s.memorySys

inductive Stage : S → S → Prop where
  | mk (c o : Nat) : Stage (state ⟨c, none, o⟩) (state ⟨c, some (c + 2), o⟩)

inductive Publish : S → S → Prop where
  | mk (c n o : Nat) : Publish (state ⟨c, some n, o⟩) (state ⟨n, none, o⟩)

inductive Other : S → S → Prop where
  | mk (c o : Nat) (p : Option Nat) : Other (state ⟨c, p, o⟩) (state ⟨c, p, o + 1⟩)

def machine : MachineSemantics (platform Mem) where
  step s _ t := Stage s t ∨ Publish s t ∨ Other s t

def init : S := state ⟨0, none, 0⟩

/-- The scratch cell, when filled, holds the next specification value. -/
def Rel (s : S) (u : MachineState (platform Nat)) : Prop :=
  u = state (mem s).count ∧
    ∀ n, (mem s).scratch = some n → n = (mem s).count + 2

def Untouched (s t : S) : Prop :=
  (mem t).count = (mem s).count ∧ (mem t).scratch = (mem s).scratch

def OwnUntouched (s t : S) : Prop := (mem t).other = (mem s).other

def refines : Refines machine init counter where
  rel := Rel
  owns s _ t := Stage s t ∨ Publish s t
  rely := Untouched
  guarantee := OwnUntouched
  start := ⟨rfl, fun _ h => nomatch h⟩
  sim s _ t u related _ _ own := by
    obtain ⟨rfl, staged⟩ := related
    rcases own with step | step
    · cases step with
      | mk c o =>
        exact ⟨rfl, _, .refl _, rfl, fun n h => (Option.some.inj h).symm⟩
    · cases step with
      | mk c n o =>
        have next : n = c + 2 := staged n rfl
        subst n
        exact ⟨rfl, state (c + 2), .single (l := .tau) rfl trivial, rfl, fun _ h => nomatch h⟩
  env s t u related _ same := by
    obtain ⟨rfl, staged⟩ := related
    refine ⟨_, .refl _, ?_, fun n h => ?_⟩
    · rw [same.1]
    · rw [same.1]
      exact staged n (same.2 ▸ h)

def other : Component machine init where
  inv _ := True
  owns s _ t := Other s t
  rely := OwnUntouched
  guarantee := Untouched
  start := trivial
  local_step s _ t _ _ own := by
    cases own
    exact ⟨⟨rfl, rfl⟩, trivial⟩
  stable _ _ _ _ := trivial

def parts : Bool → Component machine init
  | true => refines.component
  | false => other

theorem compatible : Compatible parts := by
  intro i j ne s t _ _ guar
  cases i <;> cases j
  · exact absurd rfl ne
  · exact guar
  · exact guar
  · exact absurd rfl ne

theorem even (s : S) (reach : Reachable machine init s) : (mem s).count % 2 = 0 := by
  have all := (family_satisfied parts compatible (fun s _ t _ _ step => by
    rcases step with step | step | step
    · exact ⟨true, Or.inl step⟩
    · exact ⟨true, Or.inr step⟩
    · exact ⟨false, step⟩)).reachPost s reach
  refine refines.project (Safe := fun s => (mem s).count % 2 = 0) (fun u related held => ?_) (all true)
  rw [related.1] at held
  exact held

end LayersTest
