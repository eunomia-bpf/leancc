import Solver.Resource.Shared

/-! Several threads on one counter: an interleaving, the exact final count, the
ownership update of each step, a machine witness, and an underflow that shows
why requirements add up across threads instead of sharing one unit. -/

open Solver.Core Solver.Resource Solver.Resource.Shared Iris

def entry (acts : List Act) : Block := ⟨acts, [], true, [0], [], []⟩
/-- Takes a unit and gives it back. -/
def pin : Fn := ⟨⟨0, 1, [0], []⟩, [entry [.acq 1, .need, .rel 1]]⟩
/-- Releases a unit that its caller owns. -/
def put : Fn := ⟨⟨1, 0, [-1], []⟩, [entry [.rel 1]]⟩
def tree : Tree := .fork 1 (.leaf 0 pin) (.leaf 1 put)

theorem tree_checked : check tree = true := by decide

def pinner : Thread := ⟨0, pin, entry [.acq 1, .need, .rel 1], 0⟩
def putter : Thread := ⟨1, put, entry [.rel 1], 1⟩

theorem valid : ∀ th ∈ [pinner, putter, putter], th.Checked tree := by
  intro th mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl <;> exact ⟨rfl, rfl, by decide, .whole (by decide) _⟩

/-- Three threads, two units owned by the releasing ones and one unowned. -/
def first : World := start 1 [pinner, putter, putter]

example : first.count = 3 := by decide

-- The first thread acquires, then another releases before it is done.
def afterAcq : World :=
  ⟨4, false, [[⟨0, 0, [.need, .rel 1], none⟩], [⟨1, 0, [.rel 1], none⟩], [⟨1, 0, [.rel 1], none⟩]]⟩
def afterPut : World :=
  ⟨3, false, [[⟨0, 0, [.need, .rel 1], none⟩], [⟨1, 0, [], none⟩], [⟨1, 0, [.rel 1], none⟩]]⟩

theorem acquires : Shared.Step tree first afterAcq :=
  .thread [] [[⟨1, 0, [.rel 1], none⟩], [⟨1, 0, [.rel 1], none⟩]] (c := 3) .acq

theorem releases : Shared.Step tree afterAcq afterPut :=
  .thread [[⟨0, 0, [.need, .rel 1], none⟩]] [[⟨1, 0, [.rel 1], none⟩]] (c := 4) (.rel (by decide))

/-- The acquisition is an ownership update of the acting thread's share only. -/
example (R : UPred (Auth Nat)) :=
  Shared.view_update (c := 3) (h := 0) (c' := 4) (h' := 1) rfl R

example : Safe 1 [pinner, putter, putter] afterPut :=
  sound_shared tree_checked valid (.tail (.tail (.refl _) acquires) releases)

/-- Once all threads return, only the unowned unit remains. -/
example (w : World) (run : Shared.Steps tree first w) (done : ∀ k ∈ w.stacks, k = []) :
    w.count = 1 := by
  obtain ⟨final, who, count, net⟩ := (sound_shared tree_checked valid run).returned done
  rcases final with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> simp at who
  obtain ⟨ha, hb, hc⟩ := who
  have x := net a (by simp)
  have y := net b (by simp)
  have z := net c (by simp)
  rw [ha] at x; rw [hb] at y; rw [hc] at z
  simp only [pinner, putter, pin, put, List.mem_singleton, exists_eq_left] at x y z
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at count
  omega

/-- Each releasing thread meets its own requirement, but one unit cannot be
owned by both: the second release underflows. -/
example : ∃ w, Shared.Steps tree ⟨1, false, [[⟨1, 0, [.rel 1], none⟩], [⟨1, 0, [.rel 1], none⟩]]⟩ w ∧
    w.failed = true := by
  have one : Shared.Step tree ⟨1, false, [[⟨1, 0, [.rel 1], none⟩], [⟨1, 0, [.rel 1], none⟩]]⟩
      ⟨0, false, [[⟨1, 0, [], none⟩], [⟨1, 0, [.rel 1], none⟩]]⟩ :=
    .thread [] [[⟨1, 0, [.rel 1], none⟩]] (c := 1) (.rel (by decide))
  have two : Shared.Step tree ⟨0, false, [[⟨1, 0, [], none⟩], [⟨1, 0, [.rel 1], none⟩]]⟩
      ⟨0, true, [[⟨1, 0, [], none⟩], [⟨1, 0, [], none⟩]]⟩ :=
    .thread [[⟨1, 0, [], none⟩]] [] (c := 0) (.relShort (by decide))
  exact ⟨_, .tail (.tail (.refl _) one) two, rfl⟩

def platform : Platform where
  archId := .custom "shared-counter-test"
  memoryModel := .sequential
  ArchState := Unit
  ControlState := World
  TlbState := Unit
  PendingState := Unit
  MemoryState := Unit
  DeviceState := Unit
  IrqState := Unit
  IommuState := Unit
  BusState := Unit

def at_ (w : World) : MachineState platform where
  cpus := fun _ => ⟨(), w, (), ()⟩
  memory := fun _ => 0
  memorySys := ()
  devices := fun _ => ()
  irq := ()
  iommu := ()
  bus := ()

def read (m : MachineState platform) : World := (m.cpus 0).control

def machine : MachineSemantics platform where
  step m _ m' := Shared.Step tree (read m) (read m')

theorem safe : ContractSatisfied machine (at_ first)
    (contract read 1 [pinner, putter, putter]) :=
  Shared.verified tree_checked valid _ _ _
    ⟨rfl, fun _ _ _ _ step => .tail (.refl _) step, trivial⟩

/-- The contract is not vacuous: the machine takes the first step above. -/
theorem moves : machine.step (at_ first) .tau (at_ afterAcq) := acquires
