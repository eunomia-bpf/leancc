import Solver.Core.Order

/-! Mutual exclusion for unboundedly many processors. Each one is verified
alone; no enumeration of interleavings or of processors occurs. -/
namespace RelyGuaranteeTest
open Solver.Core Solver.EndToEnd.RelyGuarantee

def platform : Platform where
  archId := .custom "lock"
  memoryModel := .sc
  ArchState := Unit
  ControlState := Unit
  TlbState := Unit
  PendingState := Unit
  MemoryState := Option CpuId × (CpuId → Bool)
  DeviceState := Unit
  IrqState := Unit
  IommuState := Unit
  BusState := Unit

abbrev S := MachineState platform
def holder (s : S) : Option CpuId := s.memorySys.1
def critical (s : S) : CpuId → Bool := s.memorySys.2

def Kept (i : CpuId) (s t : S) : Prop :=
  (holder t = some i ↔ holder s = some i) ∧ critical t i = critical s i

/-- One processor takes a free lock or releases its own. -/
def Moves (i : CpuId) (s t : S) : Prop :=
  (holder s = none ∧ holder t = some i ∧ critical t i = true ∨
    holder s = some i ∧ holder t = none ∧ critical t i = false) ∧
  ∀ j, j ≠ i → critical t j = critical s j

def machine : MachineSemantics platform where
  step s _ t := ∃ i, Moves i s t

def init : S where
  cpus _ := ⟨(), (), (), ()⟩
  memory _ := 0
  memorySys := (none, fun _ => false)
  devices _ := ()
  irq := ()
  iommu := ()
  bus := ()

def cpu (i : CpuId) : Component machine init where
  inv s := critical s i = true ↔ holder s = some i
  owns s _ t := Moves i s t
  rely := Kept i
  guarantee s t := ∀ j, j ≠ i → Kept j s t
  start := by simp [init, critical, holder]
  local_step s _ t _ _ own := by
    obtain ⟨move, others⟩ := own
    refine ⟨fun j ne => ⟨?_, others j ne⟩, ?_⟩
    · have ne' : i ≠ j := Ne.symm ne
      rcases move with ⟨a, b, _⟩ | ⟨a, b, _⟩ <;> simp [a, b, ne']
    · rcases move with ⟨_, b, c⟩ | ⟨_, b, c⟩ <;> simp [b, c]
  stable s t held rely := by
    rw [rely.2, rely.1]
    exact held

theorem compatible : Compatible cpu := fun i _ ne _ _ _ _ g => g i ne

theorem exclusive (s : S) (reach : Reachable machine init s) (i j : CpuId)
    (hi : critical s i = true) (hj : critical s j = true) : i = j := by
  have all := (family_satisfied cpu compatible
    (fun _ _ _ _ _ step => step)).reachPost s reach
  have same : some i = some j := ((all i).mp hi).symm.trans ((all j).mp hj)
  exact Option.some.inj same

end RelyGuaranteeTest
