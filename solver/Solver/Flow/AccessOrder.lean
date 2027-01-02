import Solver.Flow.Dispatch

/-! Check whether all reads precede all writes by one invocation.
The certificate marks block entries that can follow a store. It covers
joins and cycles without unrolling, even when the store is private. -/
namespace Solver.EndToEnd.AccessOrder
open Solver.EndToEnd.SSA
open Solver.Core Solver.Machine Klean.Llvm Klean.Llvm.Effect
open Klean.Llvm.Effect.Hardware

/-- `returns` admits calls that leave the function and may return. -/
def scan (returns : Bool) (marked : List String) (term : Term) : Bool → List Stmt → Bool
  | late, [] => !late || (targets term).all marked.contains
  | late, st :: rest =>
    match st.body with
    | .load .. => !late && scan returns marked term late rest
    | .store .. => scan returns marked term true rest
    | .call c => ((scalarCall c).isSome || returns && external c) &&
        scan returns marked term late rest
    | .extram .. => false
    | _ => scan returns marked term late rest

def check (fn : Fn) (marked : List String) (returns : Bool := false) : Bool :=
  fn.blocks.any (fun a => a.label == "entry") &&
  fn.blocks.all fun a => localTerm a.term &&
    (targets a.term).all (fun n => fn.blocks.any fun b => b.label == n) &&
    scan returns marked a.term (marked.contains a.label) a.body

variable {m : List String} {late returns : Bool} {fn : Fn}

def Inv (returns : Bool) (m : List String) (late : Bool) : Control → Prop
  | .running f => check f.fn m returns = true ∧ ∃ phase : Bool,
      (late = true → phase = true) ∧ scan returns m f.block.term phase f.block.body = true
  | _ => True

theorem block {a : Block} (ok : check fn m returns = true) (mem : a ∈ fn.blocks)
    (after : late = true → m.contains a.label = true) (rt : Rt) :
    Inv returns m late (.running ⟨fn, a, rt⟩) :=
  ⟨ok, _, after, (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 a mem)).2⟩

def Safe (returns : Bool) (m : List String) (late : Bool) : Outcome → Prop
  | .ret _ => True
  | .tau x => Inv returns m late x
  | .vis req k =>
    match req with
    | .load .. => late = false ∧ ∀ res, Inv returns m late (k res)
    | .store .. | .storePoison .. => ∀ res, Inv returns m true (k res)
    | .fault .. | .call .. => ∀ res, Inv returns m late (k res)
    | _ => False

private theorem faultSafe (why : String) : Safe returns m late (fault why) := by
  simp [Safe, fault, Inv]

theorem progress {f : Frame} (addr : Resolve) (ok : Inv returns m late (.running f)) :
    Safe returns m late (next addr f) := by
  obtain ⟨all, phase, after, suffix⟩ := ok
  unfold next
  cases body : f.block.body with
  | nil =>
    simp only
    split
    · exact faultSafe _
    split
    · exact faultSafe _
    · trivial
    rename_i dest dispatch
    split
    · exact faultSafe _
    rename_i a found
    apply block all (List.mem_of_find?_eq_some found)
    intro h
    rw [body, after h] at suffix
    have label := List.find?_some found
    simp only [beq_iff_eq] at label
    rw [label]
    exact List.all_eq_true.mp (by simpa [scan] using suffix :
      (targets f.block.term).all m.contains = true) dest (jump dispatch)
  | cons st rest =>
    rw [body] at suffix
    have cont {ph : Bool} (scanTail : scan returns m f.block.term ph rest = true)
        {mode : Bool} (order : mode = true → ph = true) (t : Rt) :
        Inv returns m mode (resume f rest t) := ⟨all, ph, order, scanTail⟩
    obtain ⟨name, i⟩ := st
    simp only
    split
    · split
      · cases i <;> simp only [scan, Bool.and_eq_true] at suffix
        all_goals first
          | contradiction
          | exact cont suffix after _
          | exact cont suffix.2 after _
          | exact cont suffix (fun _ => rfl) _
      · exact faultSafe _
    rename_i shared
    cases i <;> try exact faultSafe _
    case call a =>
      simp only [scan, Bool.and_eq_true] at suffix
      simp only
      split
      · split <;>
        · intro res
          cases res <;> simp only
          all_goals repeat' split
          all_goals first | trivial | exact cont suffix.2 after _
      · exact faultSafe _
    case load =>
      simp only [scan, Bool.and_eq_true, Bool.not_eq_true'] at suffix
      simp only
      split
      · refine ⟨by cases late <;> simp_all, ?_⟩
        intro res
        cases res <;> first | trivial | exact cont suffix.2 after _
      · exact faultSafe _
    case store =>
      simp only [scan] at suffix
      simp only
      split
      · intro res; cases res <;> first | trivial | exact cont suffix id _
      · intro res; cases res <;> first | trivial | exact cont suffix id _
      · exact faultSafe _

variable {p : Platform} {d : DeviceSpec} {b : Binding} {c : CpuId}
  {s t : System p d} {l : Label}

def reads : Label → Bool
  | .vis (.memRead ..) | .vis (.mmioRead ..) => true
  | _ => false

def writes : Label → Bool
  | .vis (.memWrite ..) | .vis (.mmioWrite ..) => true
  | _ => false

theorem weaken {x : Control} (ok : Inv returns m true x) : Inv returns m late x := by
  cases x <;> try trivial
  obtain ⟨all, phase, order, tail⟩ := ok
  exact ⟨all, phase, fun _ => order rfl, tail⟩

def Transition (returns : Bool) (m : List String) (late : Bool) (l : Label) (x : Control) : Prop :=
  Inv returns m late x ∧ (writes l = true → Inv returns m true x) ∧ (late = true → reads l = false)

theorem handled {req : EffectRequest} {res : EffectResponse}
    {k : EffectResponse → Control}
    (ok : Safe returns m late (.vis req k)) (h : Handle p d b s c req res l t) :
    Transition returns m late l (k res) := by
  cases h with
  | read => exact ⟨ok.2 _, by simp [writes], by simp [ok.1]⟩
  | write | writePoison | ioPoison => exact ⟨weaken (ok _), fun _ => ok _, fun _ => rfl⟩
  | fault => exact ⟨ok _, by simp [writes], fun _ => rfl⟩
  | io =>
    rename_i dev a bank q space issue route
    simp only [Bus.Access.event, space]
    cases w : a.write <;> simp only [request, w, Bool.false_eq_true, ↓reduceIte] at ok
    · exact ⟨ok.2 _, by simp [writes], by simp [ok.1]⟩
    · exact ⟨weaken (ok _), fun _ => ok _, fun _ => rfl⟩

private theorem cpu (h : selected b c s l t) (ok : Inv returns m late (s.cpus c).control) :
    Transition returns m late l (t.cpus c).control := by
  cases h with
  | tau f x pc edge =>
    rw [pc] at ok
    have good := progress (Hardware.resolve b s c) ok
    rw [edge] at good
    simp only [setControl, ↓reduceIte]
    exact ⟨good, by simp [writes], fun _ => rfl⟩
  | ret =>
    simp [Transition, Inv, setControl, reads, writes]
  | vis u f req k res label pc edge run =>
    rw [pc] at ok
    have good := progress (Hardware.resolve b s c) ok
    rw [edge] at good
    simp only [setControl, ↓reduceIte]
    exact handled good run

def Entry (fn : Fn) (x : Control) : Prop :=
  ∃ args r, enter fn args r = some x

private theorem resumed (h : Dispatch.CallReturn c s l t)
    (ok : Inv true m late (s.cpus c).control) : Transition true m late l (t.cpus c).control := by
  cases h with
  | resume u f name a rest rt pc body external keeps =>
    rw [pc] at ok
    obtain ⟨all, phase, order, tail⟩ := ok
    rw [body] at tail
    simp only [scan, Bool.and_eq_true] at tail
    have next : Inv true m late (Effect.resume f rest rt) :=
      ⟨all, phase, order, tail.2⟩
    simp only [setControl, ↓reduceIte]
    exact ⟨next, by simp [writes], fun _ => rfl⟩

private theorem lift (ok : Inv returns m late (s.cpus c).control)
    (reach : Reachable (Dispatch.invocation returns p d b c) s t) : Inv returns m late (t.cpus c).control := by
  refine Reachable.invariant_induction (M := Dispatch.invocation returns p d b c)
    (Inv := fun u => Inv returns m late (u.cpus c).control) ok ?_ t reach
  intro u label v inv step
  have hw (h : Interleave p d b u label v) : Inv returns m late (v.cpus c).control := by
    rcases frame h c with same | run
    · rwa [same]
    exact (cpu run inv).1
  cases returns
  · exact hw step
  · change (Dispatch.returning p d b c).step u label v at step
    exact step.elim hw (fun ret => (resumed ret inv).1)

/-- The two endpoint events must be LLVM steps of the selected CPU.
The intervening execution may include arbitrary raw hardware activity. -/
private def order (returns : Bool) (p : Platform) (d : DeviceSpec) (b : Binding) (c : CpuId)
    (fn : Fn) : Contract (DMA.platform (platform p) d) where
  pre s := Entry fn (s.cpus c).control
  post s := ∀ l t, selected b c s l t → writes l = true →
    ∀ u, Reachable (Dispatch.invocation returns p d b c) t u →
      ∀ label v, selected b c u label v → reads label = false
  rely _ _ := True
  guarantee _ _ := True
  traceSafe _ := True

private def Ordered (returns : Bool) (fn : Fn) : Prop :=
  ∀ (p : Platform) (d : DeviceSpec) (b : Binding) (c : CpuId)
    (s : System p d), Entry fn (s.cpus c).control →
      ContractSatisfied (Dispatch.invocation returns p d b c) s (order returns p d b c fn)

private theorem establish (ok : check fn m returns = true) : Ordered returns fn := by
  intro p d b c s start
  refine ⟨start, fun _ _ _ _ _ => trivial, ?_, fun _ _ _ => trivial⟩
  have init : Inv returns m false (s.cpus c).control := by
    obtain ⟨args, rt, enterEq⟩ := start
    simp only [enter, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at enterEq
    obtain ⟨a, found, pc⟩ := enterEq
    rw [← pc]
    exact block ok (List.mem_of_find?_eq_some found) (by simp) _
  intro u reach l t issue write v path label z nextStep
  have after := (cpu issue (lift init reach)).2.1 write
  exact (cpu nextStep (lift after path)).2.2 rfl

def contract := order false
def Verified := Ordered false

theorem verified (ok : check fn m = true) : Verified fn := establish ok

theorem Verified.discharge {name : String} {rest : List Assumption} {goal : Prop}
    (proof : Verified fn) (start : Entry fn (s.cpus c).control)
    (caller : AllAssumptionsHold
      (⟨name, .softwareContract, ContractSatisfied (Hardware.machine p d b) s
        (contract p d b c fn)⟩ :: rest) → goal) :
    AllAssumptionsHold rest → goal :=
  contract_discharge_sound caller (proof p d b c s start)

def returningContract := order true

/-- The order of `Verified` on the machine where calls may return. Accesses
made by a callee are outside the claim. -/
def VerifiedReturning := Ordered true

theorem verifiedReturning (ok : check fn m true = true) : VerifiedReturning fn := establish ok

theorem VerifiedReturning.discharge {name : String} {rest : List Assumption} {goal : Prop}
    (proof : VerifiedReturning fn) (start : Entry fn (s.cpus c).control)
    (caller : AllAssumptionsHold
      (⟨name, .softwareContract, ContractSatisfied (Dispatch.returning p d b c) s
        (returningContract p d b c fn)⟩ :: rest) → goal) :
    AllAssumptionsHold rest → goal :=
  contract_discharge_sound caller (proof p d b c s start)

end Solver.EndToEnd.AccessOrder
