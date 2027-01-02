import Solver.Flow.Dispatch

/-! A per-CPU write exclusion contract on the interleaved LLVM hardware
machine. Other CPUs, the bus and autonomous devices may still write. -/
namespace Solver.EndToEnd.ReadOnly
open Solver.EndToEnd.SSA
open Solver.Core Solver.Machine Klean.Llvm Klean.Llvm.Effect
open Klean.Llvm.Effect.Hardware

def accepts (st : Stmt) : Bool :=
  match st.body with
  | .call c => (scalarCall c).isSome
  | .store .. | .extram .. => false
  | _ => true

def blockOK (b : Block) : Bool := localTerm b.term && b.body.all accepts

def check (f : Fn) : Bool :=
  (f.blocks.find? (fun b => b.label == "entry")).isSome && f.blocks.all blockOK

/-- `accepts` extended by calls that leave the function and may return. -/
def acceptsReturning (st : Stmt) : Bool :=
  match st.body with
  | .call c => (scalarCall c).isSome || external c
  | _ => accepts st

def returningBlockOK (b : Block) : Bool := localTerm b.term && b.body.all acceptsReturning

def checkReturning (f : Fn) : Bool :=
  (f.blocks.find? (fun b => b.label == "entry")).isSome && f.blocks.all returningBlockOK

def writesNothing (st : Stmt) : Bool :=
  match st.body with
  | .store .. | .extram .. => false
  | _ => true

theorem accepted {st : Stmt} (h : accepts st = true) : writesNothing st = true := by
  cases eq : st.body <;> simp_all [accepts, writesNothing]

theorem acceptedReturning {st : Stmt} (h : acceptsReturning st = true) :
    writesNothing st = true := by
  cases eq : st.body <;> simp_all [acceptsReturning, accepts, writesNothing]

def valid (ok : Stmt → Bool) : Control → Prop
  | .running f => f.fn.blocks.all (fun a => localTerm a.term && a.body.all ok) = true ∧
      (localTerm f.block.term && f.block.body.all ok) = true
  | _ => True

/-- A call request has no hardware handler, so it performs no write. -/
def allowed : EffectRequest → Prop
  | .load .. | .fault .. | .call .. => True
  | _ => False

def safe (A : Stmt → Bool) : Outcome → Prop
  | .tau x => valid A x
  | .ret _ => True
  | .vis req k => allowed req ∧ ∀ res, valid A (k res)

variable {A : Stmt → Bool}

theorem safe_next {f : Frame} (r : Resolve)
    (sound : ∀ st, A st = true → writesNothing st = true) (ok : valid A (.running f)) :
    safe A (next r f) := by
  obtain ⟨all, here⟩ := ok
  obtain ⟨term, body⟩ := Bool.and_eq_true_iff.mp here
  unfold next
  split
  · simp only [term, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split
    · exact ⟨trivial, fun _ => trivial⟩
    · trivial
    · split
      · exact ⟨trivial, fun _ => trivial⟩
      · rename_i b found
        exact ⟨all, List.all_eq_true.mp all b (List.mem_of_find?_eq_some found)⟩
  · rename_i st rest eq
    rw [eq, List.all_cons, Bool.and_eq_true] at body
    have clean := sound st body.1
    have tail (t : Rt) : valid A (resume f rest t) :=
      ⟨all, Bool.and_eq_true_iff.mpr ⟨term, body.2⟩⟩
    dsimp only
    split
    · split
      · exact tail _
      · exact ⟨trivial, fun _ => trivial⟩
    · rename_i ext
      cases ins : st.body <;> simp [writesNothing, internal, ins] at clean ext
      all_goals dsimp only
      all_goals split
      all_goals try split
      all_goals first
        | exact ⟨trivial, fun _ => trivial⟩
        | (refine ⟨trivial, ?_⟩
           intro res
           cases res <;> simp only
           all_goals repeat' split
           all_goals first | exact tail _ | trivial)

variable {p : Platform} {d : DeviceSpec} {b : Binding} {c : CpuId}
  {s t : System p d} {l : Label}

def readLabel : Label → Prop
  | .tau | .vis (.fault ..) | .vis (.memRead ..) | .vis (.mmioRead ..) => True
  | _ => False

theorem handler {req res} (h : Handle p d b s c req res l t) (ok : allowed req) :
    t.memory = s.memory ∧ t.memorySys = s.memorySys ∧ readLabel l := by
  cases h with
  | read | fault => exact ⟨rfl, rfl, trivial⟩
  | io =>
    rename_i dev a bank queue space route issue
    cases w : a.write <;> simp [request, w, allowed] at ok
    exact ⟨rfl, rfl, by simp [Bus.Access.event, space, w, readLabel]⟩
  | _ => exact False.elim ok

theorem cpu {r : Resolve}
    (step : Step (DMA.platform p d) r (Handle p d b) c s l t)
    (sound : ∀ st, A st = true → writesNothing st = true) (inv : valid A (s.cpus c).control) :
    valid A (t.cpus c).control ∧ t.memory = s.memory ∧ t.memorySys = s.memorySys ∧ readLabel l := by
  cases step with
  | tau f x pc h =>
    rw [pc] at inv
    have ok := safe_next r sound inv
    rw [h] at ok
    exact ⟨by simpa [setControl] using (show valid A x from ok), rfl, rfl, trivial⟩
  | ret => exact ⟨by simp [setControl, valid], rfl, rfl, trivial⟩
  | vis u f req k res l pc h handled =>
    rw [pc] at inv
    have ok := safe_next r sound inv
    rw [h] at ok
    exact ⟨by simpa [setControl] using ok.2 res, handler (t := u) handled ok.1⟩

/-- Quantify over LLVM steps of the selected CPU, even when an unrelated
hardware transition could emit an identical label. Reads may change devices. -/
private def exclusion (A : Stmt → Bool) (p : Platform) (d : DeviceSpec) (b : Binding) (c : CpuId) :
    Contract (DMA.platform (platform p) d) where
  pre s := valid A (s.cpus c).control
  post s := ∀ l t, Step (DMA.platform p d) (Hardware.resolve b s c) (Handle p d b) c s l t →
    t.memory = s.memory ∧ t.memorySys = s.memorySys ∧ readLabel l
  rely _ _ := True
  guarantee s t := valid A (s.cpus c).control → valid A (t.cpus c).control
  traceSafe _ := True

def contract := exclusion accepts
def returningContract := exclusion acceptsReturning

private theorem establish {f : Fn} {M : MachineSemantics (DMA.platform (platform p) d)}
    (entry : (f.blocks.find? (fun blk => blk.label == "entry")).isSome = true)
    (blocks : f.blocks.all (fun blk => localTerm blk.term && blk.body.all A) = true)
    (sound : ∀ st, A st = true → writesNothing st = true)
    (keep : ∀ ⦃u l v⦄, M.step u l v → valid A (u.cpus c).control → valid A (v.cpus c).control)
    (s : System p d) (args : List Word) (r : Rt) :
    ∃ x, enter f args r = some x ∧ ContractSatisfied M
      (setControl (p := DMA.platform p d) s c x) (exclusion A p d b c) := by
  obtain ⟨blk, found⟩ := Option.isSome_iff_exists.mp entry
  let x := Control.running ⟨f, blk, entryState f args r⟩
  let init := setControl (p := DMA.platform p d) s c x
  have initial : valid A (init.cpus c).control := by
    simp only [init, setControl, ↓reduceIte]
    exact ⟨blocks, List.all_eq_true.mp blocks blk (List.mem_of_find?_eq_some found)⟩
  refine ⟨x, by simp [enter, found, x], initial, fun _ _ _ _ h => keep h, ?_, fun _ _ _ => trivial⟩
  intro a hr l t step
  have inv := Reachable.invariant_induction (M := M) (init := init)
    (Inv := fun u => valid A (u.cpus c).control) initial (fun _ _ _ h edge => keep edge h) a hr
  exact (cpu step sound inv).2

private theorem installed {x : Control} (eq : x = (s.cpus c).control) :
    setControl (p := DMA.platform p d) s c x = s := by
  unfold setControl
  congr 1
  funext i
  by_cases h : i = c <;> simp [h, eq]

def Verified (f : Fn) : Prop :=
  ∀ (p : Platform) (d : DeviceSpec) (b : Binding) (c : CpuId)
    (s : System p d) (args : List Word) (r : Rt),
    ∃ x, enter f args r = some x ∧ ContractSatisfied (Hardware.machine p d b)
      (setControl (p := DMA.platform p d) s c x) (contract p d b c)

theorem verified {f : Fn} (ok : check f = true) : Verified f := by
  intro p d b c
  obtain ⟨entry, blocks⟩ := Bool.and_eq_true_iff.mp ok
  apply establish (M := Hardware.machine p d b) (A := accepts) (b := b) (c := c)
    entry blocks (fun _ => accepted)
  intro u l v step inv
  rcases frame step c with same | run
  · rwa [same]
  exact (cpu run (fun _ => accepted) inv).1

/-- Consume only the contract of this entry on this hardware instance. -/
theorem Verified.discharge {f : Fn} {args : List Word} {r : Rt} {name : String}
    {rest : List Assumption} {goal : Prop} (proof : Verified f)
    (entry : enter f args r = some (s.cpus c).control)
    (caller : AllAssumptionsHold (requiresContract (Hardware.machine p d b) s name
      (contract p d b c) :: rest) → goal) :
    AllAssumptionsHold rest → goal := by
  obtain ⟨x, start, sat⟩ := proof p d b c s args r
  rw [installed (Option.some.inj (start.symm.trans entry))] at sat
  exact Solver.EndToEnd.discharge caller sat

/-! ### Calls that return -/

/-- The exclusion of `Verified` on the machine where calls may return. It
covers the steps of this invocation only; a callee may write anything. -/
def VerifiedReturning (f : Fn) : Prop :=
  ∀ (p : Platform) (d : DeviceSpec) (b : Binding) (c : CpuId)
    (s : System p d) (args : List Word) (r : Rt),
    ∃ x, enter f args r = some x ∧ ContractSatisfied (Dispatch.returning p d b c)
      (setControl (p := DMA.platform p d) s c x) (returningContract p d b c)

private theorem returningKeeps {u v : System p d} {label : Label}
    (step : (Dispatch.returning p d b c).step u label v)
    (inv : valid acceptsReturning (u.cpus c).control) :
    valid acceptsReturning (v.cpus c).control := by
  rcases step with hw | ret
  · rcases frame hw c with same | run
    · rwa [same]
    · exact (cpu run (fun _ => acceptedReturning) inv).1
  · cases ret with
    | resume w f name a rest t pc body external keeps =>
      rw [pc] at inv
      obtain ⟨all, here⟩ := inv
      rw [body, List.all_cons] at here
      simp only [setControl, ↓reduceIte]
      refine ⟨all, ?_⟩
      simp_all

theorem verifiedReturning {f : Fn} (ok : checkReturning f = true) : VerifiedReturning f := by
  intro p d b c
  obtain ⟨entry, blocks⟩ := Bool.and_eq_true_iff.mp ok
  exact establish (M := Dispatch.returning p d b c) (A := acceptsReturning) (b := b) (c := c)
    entry blocks (fun _ => acceptedReturning) (fun _ _ _ => returningKeeps)

theorem VerifiedReturning.discharge {f : Fn} {args : List Word} {r : Rt} {name : String}
    {rest : List Assumption} {goal : Prop} (proof : VerifiedReturning f)
    (entry : enter f args r = some (s.cpus c).control)
    (caller : AllAssumptionsHold (requiresContract (Dispatch.returning p d b c) s name
      (returningContract p d b c) :: rest) → goal) :
    AllAssumptionsHold rest → goal := by
  obtain ⟨x, start, sat⟩ := proof p d b c s args r
  rw [installed (Option.some.inj (start.symm.trans entry))] at sat
  exact Solver.EndToEnd.discharge caller sat

end Solver.EndToEnd.ReadOnly
