import Solver.Certificate.Execution
import Solver.Machine.DMA
import Solver.Certificate.Path

/-! Refine logical reclamation into revocation, cache flush and physical
release. A completion may change memory without issuing a new access. -/
namespace Solver.Machine.Transaction
open Solver.Core Solver.EndToEnd

variable {base : Platform} {d : DeviceSpec} {P : Platform}

/-- At the logical release point the allocator still owns the pages.
Any remaining reference (including a handler's) or pinned transfer to
these pages must be reflected in the transaction. -/
def tracking (read : MachineState P → State) (a : Allocation P)
    (before : MachineState P → DMA.State base d) (r : Region) : Contract P where
  pre _ := True
  post s := a.reclaimed s →
    (∀ addr, r addr = true ↔ a.overlaps addr 1) ∧
    (∀ c addr, addr ∈ (before s).memorySys.refs c → a.overlaps addr 1 →
      (read s).code ≠ [] ∨ (read s).irq ≠ []) ∧
    (∀ tx ∈ (before s).iommu.outstanding, a.overlaps tx.pa 1 → (read s).bus ≠ .idle)
  rely _ _ := True
  guarantee _ _ := True
  traceSafe _ := True

/-- This includes hidden writes on completion as well as labelled reads
and writes. No bound on the number of subsequent hardware steps. -/
theorem isolated_suffix {s t : DMA.State base d} {r : Region} {tr : Trace}
    (isolated : DMA.Isolated s r) (path : Steps (DMA.machine base d) s tr t) :
    DMA.Isolated t r ∧ (∀ l ∈ tr, DMA.Avoids r l) ∧
      ∀ addr, r addr = true → t.memory addr = s.memory addr := by
  induction path with
  | refl => exact ⟨isolated, by simp, fun _ _ => rfl⟩
  | step hs _ ih =>
    obtain ⟨avoids, stable⟩ := DMA.isolated_access isolated hs
    obtain ⟨last, rest, same⟩ := ih (DMA.isolated_step isolated hs)
    refine ⟨last, ?_, fun addr ha => (same addr ha).trans (stable addr ha)⟩
    intro l mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact avoids
    · exact rest l tail

def physicalRelease (s : DMA.State base d) (r : Region) : Prop :=
  ∃ t, Steps (DMA.machine base d) s [.tau, .tau, .tau] t ∧ DMA.Free t r ∧
    ∀ tr u, Steps (DMA.machine base d) t tr u →
      DMA.Isolated u r ∧ (∀ l ∈ tr, DMA.Avoids r l) ∧
        ∀ addr, r addr = true → u.memory addr = t.memory addr

variable (M : MachineSemantics P) (init : MachineState P) (read : MachineState P → State)
  (p : Program) (a : Allocation P) (before : MachineState P → DMA.State base d) (r : Region)

/-- The drained condition is derived from replay and accounting. Revocation
and a full acknowledged flush are a sufficient physical implementation. -/
theorem reclaim_sound {n : Nat} (ok : check p n = true)
    (h : AllAssumptionsHold (requiresContract M init "allocation accounting"
      (tracking read a before r) :: residual M init read p a)) :
    noAccessAfterFree M init a ∧
      ∀ s, Reachable M init s → a.reclaimed s → physicalRelease (before s) r := by
  refine ⟨driver_no_access_after_free M init read p a ok h.2, ?_⟩
  intro s hr freed
  have hf := (h.2.1.reachPost s hr).mp freed
  obtain ⟨hc, hd⟩ := reachable_safe M init read p a ok h.2 s hr
  simp [cpuSafe, dmaSafe, hf] at hc hd
  obtain ⟨bytes, refs, transfers⟩ := h.1.reachPost s hr freed
  have drained : DMA.drained (before s) r := by
    simp only [DMA.drained, List.any_eq_false]
    constructor
    · intro c addr mem hit
      obtain ⟨_, ⟨⟨⟨⟨⟨code, irq⟩, _⟩, _⟩, _⟩, _⟩⟩ := hc
      exact (refs c addr mem ((bytes addr).mp hit)).elim (· code) (· irq)
    · intro tx mem hit
      exact transfers tx mem ((bytes tx.pa).mp hit) hd.2.2
  obtain ⟨t, steps, free, isolated⟩ := DMA.teardown_reaches_free (before s) r drained
  exact ⟨t, steps, free, fun _ _ path => isolated_suffix isolated path⟩

/-- Both software proofs must refer to the same initial state and machine.
The device specification remains a separate premise. -/
theorem reclaim_refined {n : Nat} (ok : check p n = true)
    (accounted : ContractSatisfied M init (tracking read a before r))
    (implemented : ContractSatisfied M init (software M read p a))
    (h : AllAssumptionsHold [hardware M init read p a]) :
    noAccessAfterFree M init a ∧
      ∀ s, Reachable M init s → a.reclaimed s → physicalRelease (before s) r :=
  discharge (name := "projected software effects")
    (discharge (name := "allocation accounting")
      (reclaim_sound M init read p a before r ok) accounted) implemented h

end Solver.Machine.Transaction


/-! Transfer an implementation proof along a simulation. Hidden instructions
may stutter but may not touch the tracked allocation. Hardware behavior on the
concrete machine remains a separate premise. -/
namespace Solver.EndToEnd
open Solver.Core Solver.Machine.Transaction Solver.Certificate.Path

variable {P : Platform} {M : MachineSemantics P} {init : MachineState P}
  {read : MachineState P → State} {a : Allocation P}
  {b : Binding} {regs : Registers} {p : Program}

/-- State and label obligations of a translation to a projected transaction.
The projection may rename addresses and forget unrelated instructions. -/
structure TransactionRefinement (M : MachineSemantics P) (init : MachineState P)
    (read : MachineState P → State) (a : Allocation P)
    (b : Binding) (regs : Registers) (p : Program) where
  project : Label → Option Label
  simulation : ForwardSim M (execution b regs p) project
  start : simulation.rel init (encode (initial p))
  states : ∀ s u, simulation.rel s u →
    read s = decode b u ∧ (a.reclaimed s ↔ (region b).reclaimed u)
  effects : ∀ l, autonomous l = false →
    match project l with
    | none => ¬ touches a l
    | some e => autonomous e = false ∧ (touches a l → touches (region b) e)

theorem TransactionRefinement.satisfied
    (r : TransactionRefinement M init read a b regs p) :
    ContractSatisfied M init (software M read p a) := by
  have impl := implementation b regs p
  have lift : ∀ s, Reachable M init s → ∃ u,
      Reachable (execution b regs p) (encode (initial p)) u ∧ r.simulation.rel s u := by
    rintro s ⟨tr, steps⟩
    obtain ⟨u, trace, rel⟩ := r.simulation.sound_steps steps r.start
    exact ⟨u, ⟨_, trace⟩, rel⟩
  constructor
  · exact (r.states _ _ r.start).1.trans impl.initPre
  · intro s _ t hr _ l step source
    obtain ⟨u, hu, rel⟩ := lift s hr
    obtain ⟨v, trace, after⟩ := r.simulation.sim _ _ _ _ rel step
    have labels := r.effects l source
    change (read t = read s ∨ read t ∈ cpu p (read s)) ∧ _
    rw [(r.states _ _ rel).1, (r.states _ _ after).1]
    cases he : r.project l with
    | none =>
      simp only [mapTrace, he] at trace labels
      cases trace
      exact ⟨Or.inl rfl, fun access => False.elim (labels access)⟩
    | some e =>
      simp only [mapTrace, he] at trace labels
      cases trace with
      | step edge rest =>
        cases rest
        have ok := impl.stepGuar _ _ _ hu edge e edge labels.1
        exact ⟨ok.1, fun access => ok.2 (labels.2 access)⟩
  · intro s hr
    obtain ⟨u, hu, rel⟩ := lift s hr
    obtain ⟨eq, freed⟩ := r.states _ _ rel
    exact freed.trans ((impl.reachPost u hu).trans (by rw [eq]))
  · exact fun _ _ _ => trivial

def translation (M : MachineSemantics P) (init : MachineState P)
    (read : MachineState P → State) (a : Allocation P)
    (b : Binding) (regs : Registers) (p : Program) : Assumption :=
  ⟨"transaction simulation and physical footprint", .binaryBinding,
    Nonempty (TransactionRefinement M init read a b regs p)⟩

/-- Transfer the checked witness to any derivation of these paths under
the same ordering and drain settings. The remaining obligations concern
the actual translation and device, independently of the search procedure. -/
theorem linked_transaction {s : Slice} {q : Program} {n : Nat}
    (witness : Realizes s p) (ok : check p n = true) (derived : Realizes s q)
    (release : p.releaseOrders = q.releaseOrders) (reset : p.resetDrains = q.resetDrains)
    (h : AllAssumptionsHold [translation M init read a b regs q, hardware M init read q a]) :
    noAccessAfterFree M init a := by
  obtain rfl := witness.unique derived release reset
  obtain ⟨r⟩ := h.1
  exact discharge (name := "projected software effects")
    (driver_no_access_after_free M init read p a ok) r.satisfied h.2

end Solver.EndToEnd

/-
  Solver.EndToEnd.Quiescence — stale references across whole executions.

  Translation caches, pinned transfers and held references outlive the entry
  they were copied from. Once the source is retracted, a holder observed
  without the object at any one state of an execution never regains it.
  Different holders may be observed at different states, so no simultaneous
  flush is assumed. Caches filled from other caches drain in stages.
-/

namespace Solver.EndToEnd.Quiescence
open Solver.Core

section Generic
variable {P : Platform} {M : MachineSemantics P}

/-- An execution together with every state it visits, endpoints included. -/
inductive Run (M : MachineSemantics P) :
    MachineState P → List (MachineState P) → MachineState P → Prop where
  | refl (s : MachineState P) : Run M s [s] s
  | step {s m t : MachineState P} {l : Label} {xs : List (MachineState P)} :
      M.step s l m → Run M m xs t → Run M s (s :: xs) t

theorem Run.of_steps {s t : MachineState P} {tr : Trace} (h : Steps M s tr t) :
    ∃ xs, Run M s xs t := by
  induction h with
  | refl s => exact ⟨_, .refl s⟩
  | step hs _ ih =>
    obtain ⟨xs, run⟩ := ih
    exact ⟨_, .step hs run⟩

theorem Run.steps {s t : MachineState P} {xs : List (MachineState P)} (h : Run M s xs t) :
    ∃ tr, Steps M s tr t := by
  induction h with
  | refl s => exact ⟨[], .refl s⟩
  | step hs _ ih =>
    obtain ⟨tr, path⟩ := ih
    exact ⟨_, .step hs path⟩

/-- A step invariant holds at every visited state. -/
theorem Run.invariant {Inv : MachineState P → Prop}
    (preserve : ∀ s l t, Inv s → M.step s l t → Inv t)
    {s t : MachineState P} {xs : List (MachineState P)} (run : Run M s xs t)
    (init : Inv s) : ∀ x ∈ xs, Inv x := by
  induction run with
  | refl => simpa using init
  | step hs _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | tail
    · exact init
    · exact ih (preserve _ _ _ init hs) x tail

theorem Run.last_mem {s t : MachineState P} {xs : List (MachineState P)}
    (run : Run M s xs t) : t ∈ xs := by
  induction run with
  | refl => simp
  | step _ _ ih => exact List.mem_cons_of_mem _ ih

/-- Consecutive executions visit the union of their states. -/
theorem Run.append {s m t : MachineState P} {xs ys : List (MachineState P)}
    (first : Run M s xs m) (second : Run M m ys t) :
    ∃ zs, Run M s zs t ∧ ∀ x, x ∈ zs ↔ x ∈ xs ∨ x ∈ ys := by
  induction first with
  | refl =>
    refine ⟨ys, second, fun x => ⟨.inr, fun h => h.elim (fun e => ?_) id⟩⟩
    obtain rfl := List.mem_singleton.mp e
    cases second <;> simp
  | step hs _ ih =>
    obtain ⟨zs, run, same⟩ := ih second
    exact ⟨_, .step hs run, fun x => by simp [same, or_assoc]⟩

/-- A family of cached references. `fill` is the only hardware obligation:
a step gives a holder nothing it did not already hold or find at the source. -/
structure Cache (M : MachineSemantics P) (Holder Obj : Type) where
  holds  : MachineState P → Holder → Obj → Prop
  source : MachineState P → Holder → Obj → Prop
  fill   : ∀ s l t h o, M.step s l t → holds t h o → holds s h o ∨ source s h o

variable {Holder Obj : Type} (c : Cache M Holder Obj)

/-- One absent observation suffices while the source stays retracted. -/
theorem Cache.drained {s t : MachineState P} {xs : List (MachineState P)}
    (run : Run M s xs t) {h : Holder} {o : Obj}
    (retracted : ∀ x ∈ xs, ¬ c.source x h o)
    (observed : ∃ x ∈ xs, ¬ c.holds x h o) : ¬ c.holds t h o := by
  have keep : ∀ {s l t}, M.step s l t → ¬ c.source s h o → ¬ c.holds s h o →
      ¬ c.holds t h o := fun step src absent held =>
    (c.fill _ _ _ _ _ step held).elim absent src
  induction run with
  | refl => simpa using observed
  | step hs rest ih =>
    refine ih (fun x hx => retracted x (List.mem_cons_of_mem _ hx)) ?_
    obtain ⟨x, hx, absent⟩ := observed
    rcases List.mem_cons.mp hx with rfl | tail
    · exact ⟨_, by cases rest <;> simp, keep hs (retracted _ List.mem_cons_self) absent⟩
    · exact ⟨x, tail, absent⟩

/-- After a holder is empty it stays empty at every later visited state. -/
theorem Cache.absent {s t : MachineState P} {xs : List (MachineState P)}
    (run : Run M s xs t) {h : Holder} {o : Obj}
    (retracted : ∀ x ∈ xs, ¬ c.source x h o) (empty : ¬ c.holds s h o) :
    ∀ x ∈ xs, ¬ c.holds x h o := by
  induction run with
  | refl => simpa using empty
  | step hs _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | tail
    · exact empty
    · refine ih (fun y hy => retracted y (List.mem_cons_of_mem _ hy)) ?_ x tail
      exact fun held => (c.fill _ _ _ _ _ hs held).elim empty (retracted _ List.mem_cons_self)

end Generic

section Hardware
open Solver.Machine

variable {base : Platform} {d : DeviceSpec}

/-- Neither a live page table nor a device domain maps the region. -/
def Revoked (s : DMA.State base d) (r : Region) : Prop :=
  (∀ c v p, s.memorySys.tables c v = some p → r p = false) ∧ DMA.NoDeviceRights s r

theorem revoked_revokeRegion (s : DMA.State base d) (r : Region) :
    Revoked (DMA.revokeRegion s r) r := by
  constructor
  · intro c v p hp
    simp [DMA.revokeRegion, Option.filter_eq_some_iff] at hp
    exact hp.2
  · intro n v m hm
    simp [DMA.revokeRegion, Option.filter_eq_some_iff] at hm
    exact hm.2

/-- No hardware or teardown step restores a revoked mapping. -/
theorem revoked_step {s t : DMA.State base d} {l : Label} {r : Region}
    (safe : Revoked s r) (hs : DMA.Step base d s l t) : Revoked t r := by
  obtain ⟨pt, rights⟩ := safe
  cases hs with
  | issue dev id v data tx next _ submit =>
    obtain ⟨_, _, _, _, tables, _⟩ := IommuState.submit_spec submit
    exact ⟨pt, fun n a m h => rights n a m (by simpa only [tables] using h)⟩
  | revoke n v =>
    refine ⟨pt, fun k a m h => ?_⟩
    simp only [IommuState.unmap] at h
    split at h
    · contradiction
    · exact rights k a m h
  | unmap c v =>
    refine ⟨fun k a p h => ?_, rights⟩
    simp only [DMA.update] at h
    split at h
    · simp only [MMU.invlpg] at h
      split at h
      · contradiction
      · exact pt c a p h
    · exact pt k a p h
  | revokeAll region =>
    refine ⟨fun c v p h => ?_, fun n v m h => ?_⟩
    · simp [DMA.revokeRegion, Option.filter_eq_some_iff] at h
      exact pt c v p h.1
    · simp [DMA.revokeRegion, Option.filter_eq_some_iff] at h
      exact rights n v m h.1
  | _ => exact ⟨pt, rights⟩

/-- Per-CPU translation caches, filled only by page walks. -/
def tlb : Cache (DMA.machine base d) CpuId (CpuVA × PhysAddr) where
  holds s c o := (s.cpus c).tlb o.1 = some o.2
  source s c o := s.memorySys.tables c o.1 = some o.2
  fill s l t k o hs held := by
    change DMA.Step base d s l t at hs
    cases hs with
    | walk c v miss =>
      simp only [DMA.update] at held
      split at held
      · rename_i eq
        subst k
        simp only [MMU.translate, miss, MMU.walk] at held
        split at held
        · rename_i same
          exact .inr (same ▸ held)
        · exact .inl held
      · exact .inl held
    | invlpg c v =>
      simp only [DMA.update] at held
      split at held
      · rename_i eq
        subst k
        simp only [MMU.invlpg] at held
        split at held
        · contradiction
        · exact .inl held
      · exact .inl held
    | shootdown ack v =>
      simp only [MMU.shootdown] at held
      split at held
      · simp only [MMU.invlpg] at held
        split at held
        · contradiction
        · exact .inl held
      · exact .inl held
    | flushCaches => simp [DMA.flushAll] at held
    | _ => exact .inl held

/-- Per-device IOTLB entries, filled by submissions from domain tables. -/
def iotlb : Cache (DMA.machine base d) DeviceId (DeviceVA × Mapping) where
  holds s k o := s.iommu.iotlb k o.1 = some o.2
  source s _ o := ∃ n, s.iommu.translations n o.1 = some o.2
  fill s l t k o hs held := by
    change DMA.Step base d s l t at hs
    cases hs with
    | issue dev id v data tx next _ submit =>
      obtain ⟨m, hit, _, _, _, cached⟩ := IommuState.submit_spec submit
      simp only [cached] at held
      split at held
      · rename_i eq
        obtain ⟨rfl, same⟩ := eq
        obtain rfl := Option.some.inj held
        rw [← same] at hit
        unfold IommuState.lookup at hit
        cases old : s.iommu.iotlb k o.1 with
        | some x => exact .inl (by simpa [old, eq_comm] using hit)
        | none =>
          simp [old, Option.bind_eq_some_iff] at hit
          exact .inr ⟨_, hit.choose_spec.2⟩
      · exact .inl held
    | invalidate dev v =>
      simp only [IommuState.invalidate] at held
      split at held
      · contradiction
      · exact .inl held
    | flushCaches => simp [DMA.flushAll] at held
    | _ => exact .inl held

/-- Allocator references held by CPUs and handlers are only ever dropped. -/
def refs : Cache (DMA.machine base d) CpuId PhysAddr where
  holds s c p := p ∈ s.memorySys.refs c
  source _ _ _ := False
  fill s l t k p hs held := by
    change DMA.Step base d s l t at hs
    refine .inl ?_
    cases hs with
    | dropRef c q =>
      simp only [DMA.update] at held
      split at held
      · rename_i eq
        subst k
        exact List.mem_of_mem_erase held
      · exact held
    | _ => exact held

/-- A submission pins the looked-up byte under the submitting device. -/
private theorem submitted {s next : IommuState} {dev : DeviceId} {id : Nat}
    {v : DeviceVA} {data : Option UInt8} {tx : Transfer}
    (h : s.submit dev id v data = some (tx, next)) :
    ∃ a, s.lookup dev v = some a ∧ tx.dev = dev ∧ tx.pa = a.pa ∧
      next.outstanding = tx :: s.outstanding := by
  obtain ⟨a, hit, dest, queued, _⟩ := IommuState.submit_spec h
  refine ⟨a, hit, ?_, dest, queued⟩
  simp only [IommuState.submit, hit, Option.bind_eq_bind, Option.bind_some, guard, failure] at h
  repeat' first | simp at h | split at h
  all_goals
    obtain ⟨rfl, _⟩ := h
    rfl

/-- Pinned transfers. Their source is the second level above: either a domain
table or a possibly stale IOTLB entry, so they drain after both. -/
def pins : Cache (DMA.machine base d) (DeviceId × Nat) PhysAddr where
  holds s k p := ∃ x ∈ s.iommu.outstanding, (x.dev, x.id) = k ∧ x.pa = p
  source s k p := ∃ v m, m.pa = p ∧
    (iotlb.holds s k.1 (v, m) ∨ iotlb.source s k.1 (v, m))
  fill s l t k p hs held := by
    change DMA.Step base d s l t at hs
    cases hs with
    | issue dev id v data tx next _ submit =>
      obtain ⟨y, mem, key, dest⟩ := held
      obtain ⟨m, hit, owner, pinned, queued⟩ := submitted submit
      simp only [queued, List.mem_cons] at mem
      rcases mem with rfl | old
      · refine .inr ⟨v, m, pinned.symm.trans dest, ?_⟩
        have who : k.1 = dev := by rw [← key]; exact owner
        rw [who]
        unfold IommuState.lookup at hit
        cases cached : s.iommu.iotlb dev v with
        | some x => exact .inl (by simpa [iotlb, cached, eq_comm] using hit)
        | none =>
          simp [cached, Option.bind_eq_some_iff] at hit
          exact .inr ⟨_, hit.choose_spec.2⟩
      · exact .inl ⟨y, old, key, dest⟩
    | complete tx next pending h =>
      obtain ⟨y, mem, key, dest⟩ := held
      exact .inl ⟨y, List.mem_of_mem_erase mem, key, dest⟩
    | _ => exact .inl held

/-- Once the region is revoked, a TLB or IOTLB entry, a CPU reference and a
pinned transfer each need only be observed gone once. Translation holders may
be observed at any states. Transfers are observed after the IOTLB stage,
since a stale IOTLB entry can still submit new ones. -/
theorem isolated_after_grace {s m t : DMA.State base d} {r : Region}
    {xs ys : List (DMA.State base d)}
    (first : Run (DMA.machine base d) s xs m) (second : Run (DMA.machine base d) m ys t)
    (revoked : Revoked s r)
    (cpuRefs : ∀ c p, r p = true → ∃ x ∈ xs ++ ys, ¬ refs.holds x c p)
    (cpuTlb : ∀ c v p, r p = true → ∃ x ∈ xs ++ ys, ¬ tlb.holds x c (v, p))
    (devTlb : ∀ k v (a : Mapping), r a.pa = true → ∃ x ∈ xs, ¬ iotlb.holds x k (v, a))
    (drain : ∀ k p, r p = true → ∃ x ∈ ys, ¬ pins.holds x k p) :
    DMA.Isolated t r := by
  have keep : ∀ a (l : Label) b, Revoked a r → (DMA.machine base d).step a l b → Revoked b r :=
    fun _ _ _ h step => revoked_step h step
  have inFirst := first.invariant keep revoked
  have revokedM := inFirst m first.last_mem
  have inSecond := second.invariant keep revokedM
  have everywhere : ∀ x ∈ xs ++ ys, Revoked x r := fun x hx =>
    (List.mem_append.mp hx).elim (inFirst x) (inSecond x)
  obtain ⟨whole, run, visited⟩ := first.append second
  have same : ∀ x, x ∈ whole ↔ x ∈ xs ++ ys := fun x => by simp [visited]
  have rev : ∀ x ∈ whole, Revoked x r := fun x hx => everywhere x ((same x).mp hx)
  have seen : ∀ {Q : DMA.State base d → Prop}, (∃ x ∈ xs ++ ys, Q x) → ∃ x ∈ whole, Q x :=
    fun ⟨x, hx, q⟩ => ⟨x, (same x).mpr hx, q⟩
  have off : ∀ {p}, r p = false → r p = true → False := fun a b => by simp [a] at b
  have noRefs : ∀ c p, r p = true → ¬ refs.holds t c p := fun c p hp =>
    refs.drained run (fun _ _ => id) (seen (cpuRefs c p hp))
  have noTlb : ∀ c v p, r p = true → ¬ tlb.holds t c (v, p) := fun c v p hp =>
    tlb.drained run (fun x hx src => off ((rev x hx).1 _ _ _ src) hp) (seen (cpuTlb c v p hp))
  have ioSource : ∀ x : DMA.State base d, Revoked x r → ∀ k v (a : Mapping), r a.pa = true →
      ¬ iotlb.source x k (v, a) :=
    fun x hx _ v a ha (src : ∃ n, x.iommu.translations n v = some a) =>
      src.elim fun _ found => off (hx.2 _ _ _ found) ha
  have noIoM : ∀ k v (a : Mapping), r a.pa = true → ¬ iotlb.holds m k (v, a) := fun k v a ha =>
    iotlb.drained first (fun x hx => ioSource x (inFirst x hx) k v a ha) (devTlb k v a ha)
  have noIoSecond : ∀ k v (a : Mapping), r a.pa = true → ∀ x ∈ ys, ¬ iotlb.holds x k (v, a) :=
    fun k v a ha => iotlb.absent second
      (fun x hx => ioSource x (inSecond x hx) k v a ha) (noIoM k v a ha)
  have noPins : ∀ k p, r p = true → ¬ pins.holds t k p := by
    intro k p hp
    refine pins.drained second (fun x hx ⟨v, a, eq, src⟩ => ?_) (drain k p hp)
    have ha : r a.pa = true := by rw [eq]; exact hp
    exact src.elim (noIoSecond _ v a ha x hx) (ioSource x (inSecond x hx) _ v a ha)
  have no : ∀ {p}, (r p = true → False) → r p = false := fun h => Bool.eq_false_iff.mpr h
  have revT := inSecond t second.last_mem
  refine ⟨⟨fun c p h => no fun hp => noRefs c p hp h, revT.1⟩, revT.2, ?_,
    fun c v p h => no fun hp => noTlb c v p hp h, fun k v a h => no fun hp => ?_⟩
  · exact fun x hx => no fun hp => noPins (x.dev, x.id) x.pa hp ⟨x, hx, rfl, rfl⟩
  · exact iotlb.absent second (fun x hx => ioSource x (inSecond x hx) k v a hp)
      (noIoM k v a hp) t second.last_mem h

/-- After the grace periods no later execution touches the region, including
walks, stale submissions and transfer completions. -/
theorem no_access_after_grace {s m t u : DMA.State base d} {r : Region}
    {xs ys : List (DMA.State base d)} {tr : Trace}
    (first : Run (DMA.machine base d) s xs m) (second : Run (DMA.machine base d) m ys t)
    (revoked : Revoked s r)
    (cpuRefs : ∀ c p, r p = true → ∃ x ∈ xs ++ ys, ¬ refs.holds x c p)
    (cpuTlb : ∀ c v p, r p = true → ∃ x ∈ xs ++ ys, ¬ tlb.holds x c (v, p))
    (devTlb : ∀ k v (a : Mapping), r a.pa = true → ∃ x ∈ xs, ¬ iotlb.holds x k (v, a))
    (drain : ∀ k p, r p = true → ∃ x ∈ ys, ¬ pins.holds x k p)
    (later : Steps (DMA.machine base d) t tr u) :
    DMA.Isolated u r ∧ (∀ l ∈ tr, DMA.Avoids r l) ∧
      ∀ addr, r addr = true → u.memory addr = t.memory addr :=
  Solver.Machine.Transaction.isolated_suffix
    (isolated_after_grace first second revoked cpuRefs cpuTlb devTlb drain) later

end Hardware
end Solver.EndToEnd.Quiescence
