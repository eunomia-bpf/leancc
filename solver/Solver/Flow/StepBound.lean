import Solver.Flow.Dispatch
import Solver.Isa.StraightTemplate

/-! A bound on the number of steps taken by one LLVM invocation. A rank
records the remaining budget *after* each block's terminator. The checker
uses the actual dispatch lookup and the lengths of the emitted bodies.

`VerifiedReturning` covers functions that make calls: each return to the
selected CPU counts as one of its own steps, and callee steps are excluded.
`VerifiedBranching` adds the labels taken by `asm goto`. -/
namespace Solver.EndToEnd.StepBound
open Solver.EndToEnd.SSA
open Solver.Core Solver.Machine Klean.Llvm Klean.Llvm.Effect
open Klean.Llvm.Effect.Hardware

abbrev Ranks := List (String × Nat)

def credit (r : Ranks) (label : String) := (r.lookup label).getD 0

def cost (r : Ranks) (b : Block) := b.body.length + 1 + credit r b.label

def edges (f : Fn) (r : Ranks) (b : Block) : Bool :=
  (targets b.term).all fun dest =>
    ((f.blocks.find? fun a => a.label == dest).any fun a => cost r a ≤ credit r b.label)

def check (f : Fn) (r : Ranks) (limit : Nat) : Bool :=
  ((f.blocks.find? fun a => a.label == "entry").any fun a => cost r a == limit) &&
  f.blocks.all (edges f r)

/-- The terminators `AsmGoto` models: a `callbr` must be inline assembly
without outputs. Other terminators are unaffected. -/
def resumable : Term → Bool
  | .callbr a _ _ => a.ret.isNone && match a.callee with
    | .asm .. => true
    | _ => false
  | _ => true

/-- The rank check, on a function whose `callbr` terminators are all modelled.
Without the second part a bound would cover a machine that stops at a branch
the function can take. -/
def checkBranching (f : Fn) (r : Ranks) (limit : Nat) : Bool :=
  check f r limit && f.blocks.all fun b => resumable b.term

def remaining (r : Ranks) : Control → Nat
  | .running f => cost r f.block
  | _ => 0

private def valid (r : Ranks) : Control → Prop
  | .running f => f.fn.blocks.all (edges f.fn r) = true ∧ edges f.fn r f.block = true
  | _ => True

private def drops (r : Ranks) (f : Frame) (x : Control) : Prop :=
  valid r x ∧ remaining r x < cost r f.block

private def decreases (r : Ranks) (f : Frame) : Outcome → Prop
  | .tau x => drops r f x
  | .ret v => drops r f (.halted v)
  | .vis _ k => ∀ res, drops r f (k res)

/-- An output-free `asm goto` resumes at one of its labels. The assembly may
change memory and devices, but it cannot rebind SSA registers. One with
outputs has no step here, since the syntax does not record where they go. -/
inductive AsmGoto {p : Platform} {d : DeviceSpec} (c : CpuId) :
    System p d → Label → System p d → Prop where
  | resume (s u : System p d) (f : Frame) (a : Call) (text : String)
      (effect : Bool) (t : String) (others : List String) (dest : String) (b : Block) (rt : Rt)
      (pc : (s.cpus c).control = .running f)
      (empty : f.block.body = [])
      (term : f.block.term = .callbr a t others)
      (assembly : a.callee = .asm text effect)
      (outputFree : a.ret = none)
      (listed : dest ∈ t :: others)
      (found : f.fn.blocks.find? (fun x => x.label == dest) = some b)
      (keeps : ∀ m, rt.get m = f.rt.get m) :
      AsmGoto c s .tau (setControl u c (.running ⟨f.fn, b, rt.arrive f.block.label⟩))

/-- The returning-call machine together with the branches of `asm goto`. The
terminator's own fault step also remains, so this over-approximates. -/
def branching (p : Platform) (d : DeviceSpec) (b : Binding) (c : CpuId) :
    MachineSemantics (Dispatch.Target p d) :=
  ⟨fun s l u => (Dispatch.returning p d b c).step s l u ∨ AsmGoto c s l u⟩

private theorem faulted (r : Ranks) (f : Frame) (why : String) :
    drops r f (.faulted why) := by
  refine ⟨trivial, ?_⟩
  simp only [remaining, cost]
  omega

private theorem descent {r : Ranks} {f : Frame} (addr : Resolve)
    (ok : valid r (.running f)) : decreases r f (next addr f) := by
  obtain ⟨all, here⟩ := ok
  unfold next
  split
  · split
    · exact fun _ => faulted ..
    dsimp only
    split
    · exact fun _ => faulted ..
    · refine ⟨trivial, ?_⟩
      simp only [remaining, cost]
      omega
    · rename_i dest dispatch
      split
      · exact fun _ => faulted ..
      · rename_i blk found
        have edge := List.all_eq_true.mp here dest (jump dispatch)
        simp only [found, Option.any_some, decide_eq_true_eq] at edge
        refine ⟨⟨all, List.all_eq_true.mp all blk (List.mem_of_find?_eq_some found)⟩, ?_⟩
        change cost r blk < cost r f.block
        unfold cost at *
        omega
  · rename_i st rest eq
    have tail (t : Rt) : drops r f (resume f rest t) := by
      refine ⟨⟨all, here⟩, ?_⟩
      simp [remaining, resume, cost, eq, Nat.add_assoc]
    dsimp only
    split
    · split
      · exact tail _
      · exact fun _ => faulted ..
    · split <;> repeat' first
        | exact fun _ => faulted ..
        | exact tail _
        | exact faulted ..
        | (intro res; cases res <;> dsimp only)
        | split

variable {p : Platform} {d : DeviceSpec} {b : Binding} {c : CpuId}
  {s t : System p d} {l : Label} {r : Ranks}

private theorem cpu (step : selected b c s l t) (ok : valid r (s.cpus c).control) :
    valid r (t.cpus c).control ∧ remaining r (t.cpus c).control < remaining r (s.cpus c).control := by
  cases step with
  | tau f x pc h | ret f x pc h =>
    rw [pc] at ok ⊢
    have nextOk := descent (Hardware.resolve b s c) ok
    rw [h] at nextOk
    simp only [setControl, ↓reduceIte]
    exact nextOk
  | vis u f req k res l pc h _ =>
    rw [pc] at ok ⊢
    have nextOk := descent (Hardware.resolve b s c) ok
    rw [h] at nextOk
    simp only [setControl, ↓reduceIte]
    exact nextOk res

/-- One step of this invocation on the returning-call machine: a CPU step,
or the return from one of its calls. -/
def own (b : Binding) (c : CpuId) (s : System p d) (l : Label) (t : System p d) : Prop :=
  selected b c s l t ∨ Dispatch.CallReturn c s l t

private theorem resumed (step : Dispatch.CallReturn c s l t) (ok : valid r (s.cpus c).control) :
    valid r (t.cpus c).control ∧ remaining r (t.cpus c).control < remaining r (s.cpus c).control := by
  cases step with
  | resume u f name a rest rt pc body external keeps =>
    rw [pc] at ok ⊢
    simp only [setControl, ↓reduceIte]
    refine ⟨ok, ?_⟩
    simp [remaining, Effect.resume, cost, body, Nat.add_assoc]

private theorem branched (step : AsmGoto c s l t) (ok : valid r (s.cpus c).control) :
    valid r (t.cpus c).control ∧ remaining r (t.cpus c).control < remaining r (s.cpus c).control := by
  cases step with
  | resume u f a text effect t others dest blk rt pc empty term assembly outputFree listed
      found keeps =>
    rw [pc] at ok ⊢
    obtain ⟨all, here⟩ := ok
    have edge := List.all_eq_true.mp here dest (by rw [term]; exact listed)
    simp only [found, Option.any_some, decide_eq_true_eq] at edge
    simp only [setControl, ↓reduceIte]
    refine ⟨⟨all, List.all_eq_true.mp all blk (List.mem_of_find?_eq_some found)⟩, ?_⟩
    change cost r blk < cost r f.block
    unfold cost at *
    omega

/-- The machines share one instrumented transition. They differ in which
transitions of the selected invocation consume a unit of credit. -/
private inductive Mode where
  | cpu
  | returning
  | branching

private def machine : Mode → (p : Platform) → (d : DeviceSpec) → Binding → CpuId →
    MachineSemantics (Dispatch.Target p d)
  | .cpu => fun p d b _ => Hardware.machine p d b
  | .returning => Dispatch.returning
  | .branching => branching

private def counts : Mode → Binding → CpuId → System p d → Label → System p d → Prop
  | .cpu => selected
  | .returning => own
  | .branching => fun b c s l t => own b c s l t ∨ AsmGoto c s l t

variable {mode : Mode}

private theorem own_drop (run : own b c s l t) (ok : valid r (s.cpus c).control) :
    valid r (t.cpus c).control ∧ remaining r (t.cpus c).control < remaining r (s.cpus c).control :=
  run.elim (fun h => cpu h ok) (fun h => resumed h ok)

private theorem counts_drop (run : counts mode b c s l t) (ok : valid r (s.cpus c).control) :
    valid r (t.cpus c).control ∧ remaining r (t.cpus c).control < remaining r (s.cpus c).control := by
  cases mode
  · exact cpu run ok
  · exact own_drop run ok
  · exact Or.elim (show own b c s l t ∨ AsmGoto c s l t from run)
      (fun h => own_drop h ok) (fun h => branched h ok)

private theorem split_returning (h : (Dispatch.returning p d b c).step s l t) :
    (t.cpus c).control = (s.cpus c).control ∨ own b c s l t :=
  Or.elim h (fun hw => (frame hw c).imp_right (fun run => Or.inl run))
    (fun ret => .inr (.inr ret))

private theorem split_step (h : (machine mode p d b c).step s l t) :
    (t.cpus c).control = (s.cpus c).control ∨ counts mode b c s l t := by
  cases mode
  · exact frame h c
  · exact split_returning h
  · exact Or.elim (show (Dispatch.returning p d b c).step s l t ∨ AsmGoto c s l t from h)
      (fun h => (split_returning h).imp_right Or.inl) (fun h => .inr (.inr h))

/-- Count by transition, since the label alone cannot identify the CPU. -/
private def instrument (mode : Mode) (p : Platform) (d : DeviceSpec) (b : Binding) (c : CpuId)
    (a : System p d × Nat) (l : Label) (z : System p d × Nat) : Prop :=
  (machine mode p d b c).step a.1 l z.1 ∧
    (((z.1.cpus c).control = (a.1.cpus c).control ∧ z.2 = a.2) ∨
     (counts mode b c a.1 l z.1 ∧ z.2 = a.2 + 1))

private theorem erase (mode : Mode) (p : Platform) (d : DeviceSpec) (b : Binding) (c : CpuId) :
    GhostErasure (machine mode p d b c).step (instrument mode p d b c) where
  sound _ _ _ _ _ h := h.1
  complete s n l t step := by
    rcases split_step step with eq | run
    · exact ⟨n, step, .inl ⟨eq, rfl⟩⟩
    · exact ⟨n + 1, step, .inr ⟨run, rfl⟩⟩

private theorem budget {a z : System p d × Nat} {tr : Trace}
    (path : InstSteps (instrument mode p d b c) a tr z) (ok : valid r (a.1.cpus c).control) :
    z.2 + remaining r (z.1.cpus c).control ≤ a.2 + remaining r (a.1.cpus c).control := by
  induction path with
  | refl => exact Nat.le_refl _
  | step h _ ih =>
    rcases h.2 with ⟨eq, same⟩ | ⟨run, inc⟩
    · have tail := ih (by rwa [eq])
      rwa [same, eq] at tail
    · obtain ⟨after, lt⟩ := counts_drop run ok
      have tail := ih after
      omega

private def limits (mode : Mode) (p : Platform) (d : DeviceSpec) (b : Binding) (c : CpuId)
    (r : Ranks) (limit : Nat) : Contract (DMA.platform (platform p) d) where
  pre s := remaining r (s.cpus c).control = limit
  post s := (∀ l t, counts mode b c s l t →
      remaining r (t.cpus c).control < remaining r (s.cpus c).control) ∧
    ∀ tr t n, InstSteps (instrument mode p d b c) (s, 0) tr (t, n) →
      n + remaining r (t.cpus c).control ≤ remaining r (s.cpus c).control
  rely _ _ := True
  guarantee s t := remaining r (t.cpus c).control ≤ remaining r (s.cpus c).control
  traceSafe _ := True

/-- Entry must exist for every argument list and runtime. The contract
applies to any initial machine with that control, including pending DMA. -/
private def Checked (mode : Mode) (f : Fn) (r : Ranks) (limit : Nat) : Prop :=
  ∀ (args : List Word) (rt : Rt), ∃ x, enter f args rt = some x ∧
    ∀ (p : Platform) (d : DeviceSpec) (b : Binding) (c : CpuId) (s : System p d),
      (s.cpus c).control = x →
      ContractSatisfied (machine mode p d b c) s (limits mode p d b c r limit)

private theorem sound (mode : Mode) {f : Fn} {limit : Nat} (ok : check f r limit = true) :
    Checked mode f r limit := by
  intro args rt
  obtain ⟨entry, all⟩ := Bool.and_eq_true_iff.mp ok
  cases found : f.blocks.find? (fun a => a.label == "entry") with
  | none => simp [found] at entry
  | some blk =>
    simp only [found, Option.any_some, beq_iff_eq] at entry
    let x := Control.running ⟨f, blk, entryState f args rt⟩
    refine ⟨x, by simp [enter, found, x], ?_⟩
    intro p d b c s pc
    have start : valid r (s.cpus c).control := by
      rw [pc]
      exact ⟨all, List.all_eq_true.mp all blk (List.mem_of_find?_eq_some found)⟩
    have inv := View.frameLift_sound (M := machine mode p d b c) (Inv := valid r)
      (fun u => (u.cpus c).control)
      (fun a _ z => valid r a → valid r z)
      (fun _ _ _ h => (split_step h).imp_right fun run v => (counts_drop run v).1)
      start (fun _ _ _ v h => h v)
    refine ⟨?_, ?_, ?_, fun _ _ _ => trivial⟩
    · change remaining r (s.cpus c).control = limit
      rw [pc]
      exact entry
    · intro a l t reach h
      change remaining r (t.cpus c).control ≤ remaining r (a.cpus c).control
      rcases split_step h with same | run
      · simp only [same, Nat.le_refl]
      exact Nat.le_of_lt (counts_drop run (inv a reach)).2
    · intro a reach
      refine ⟨fun _ _ run => (counts_drop run (inv a reach)).2, ?_⟩
      intro tr t n path
      simpa using budget path (inv a reach)

def counted (p : Platform) (d : DeviceSpec) (b : Binding) (c : CpuId) :=
  instrument .cpu p d b c

theorem erasure (p : Platform) (d : DeviceSpec) (b : Binding) (c : CpuId) :
    GhostErasure (Hardware.machine p d b).step (counted p d b c) :=
  erase .cpu p d b c

def contract (p : Platform) (d : DeviceSpec) (b : Binding) (c : CpuId) :=
  limits .cpu p d b c

def Verified (f : Fn) (r : Ranks) (limit : Nat) : Prop := Checked .cpu f r limit

theorem verified {f : Fn} {limit : Nat} (ok : check f r limit = true) :
    Verified f r limit := sound .cpu ok

theorem Verified.satisfied {f : Fn} {limit : Nat} {args : List Word} {rt : Rt}
    (proof : Verified f r limit) (entry : enter f args rt = some (s.cpus c).control) :
    ContractSatisfied (Hardware.machine p d b) s (contract p d b c r limit) := by
  obtain ⟨x, start, sat⟩ := proof args rt
  exact sat p d b c s (Option.some.inj (entry.symm.trans start))

/-- At a reachable state the counter advances exactly on selected CPU
steps, even if an unrelated step could emit the same label. -/
theorem counted_iff {init : System p d} {limit n m : Nat}
    (sat : ContractSatisfied (Hardware.machine p d b) init (contract p d b c r limit))
    (reach : Reachable (Hardware.machine p d b) init s)
    (step : counted p d b c (s, n) l (t, m)) :
    m = n + 1 ↔ selected b c s l t := by
  rcases step.2 with ⟨same, eq⟩ | ⟨run, inc⟩
  · change (t.cpus c).control = (s.cpus c).control at same
    change m = n at eq
    constructor
    · intro h
      omega
    · intro run
      have lt := (sat.reachPost s reach).1 l t run
      rw [same] at lt
      exact (Nat.lt_irrefl _ lt).elim
  · exact ⟨fun _ => run, fun _ => inc⟩

/-- Every counted prefix fits the checked entry bound. No scheduling,
successful return or fault freedom hypothesis is needed. -/
theorem Verified.bound {f : Fn} {limit n : Nat} {args : List Word} {rt : Rt} {tr : Trace}
    (proof : Verified f r limit) (entry : enter f args rt = some (s.cpus c).control)
    (path : InstSteps (counted p d b c) (s, 0) tr (t, n)) : n ≤ limit := by
  have sat := proof.satisfied (b := b) entry
  have budgetLeft := (sat.reachPost s (Reachable.refl s)).2 tr t n path
  have initial : remaining r (s.cpus c).control = limit := sat.initPre
  omega

theorem Verified.discharge {f : Fn} {limit : Nat} {args : List Word} {rt : Rt}
    {name : String} {rest : List Assumption} {goal : Prop} (proof : Verified f r limit)
    (entry : enter f args rt = some (s.cpus c).control)
    (caller : AllAssumptionsHold (requiresContract (Hardware.machine p d b) s name
      (contract p d b c r limit) :: rest) → goal) :
    AllAssumptionsHold rest → goal := by
  exact Solver.EndToEnd.discharge caller (proof.satisfied entry)

def countedReturning (p : Platform) (d : DeviceSpec) (b : Binding) (c : CpuId) :=
  instrument .returning p d b c

theorem returningErasure (p : Platform) (d : DeviceSpec) (b : Binding) (c : CpuId) :
    GhostErasure (Dispatch.returning p d b c).step (countedReturning p d b c) :=
  erase .returning p d b c

def returningContract (p : Platform) (d : DeviceSpec) (b : Binding) (c : CpuId) :=
  limits .returning p d b c

/-- The bound of `Verified` on the machine where calls may return. Termination
of callees and the fact that a call returns are not claimed. -/
def VerifiedReturning (f : Fn) (r : Ranks) (limit : Nat) : Prop := Checked .returning f r limit

theorem verifiedReturning {f : Fn} {limit : Nat} (ok : check f r limit = true) :
    VerifiedReturning f r limit := sound .returning ok

/-- Every counted prefix, including returns from calls, fits the entry bound. -/
theorem VerifiedReturning.bound {f : Fn} {limit n : Nat} {args : List Word} {rt : Rt}
    {tr : Trace} (proof : VerifiedReturning f r limit)
    (entry : enter f args rt = some (s.cpus c).control)
    (path : InstSteps (countedReturning p d b c) (s, 0) tr (t, n)) : n ≤ limit := by
  obtain ⟨x, start, all⟩ := proof args rt
  have sat := all p d b c s (Option.some.inj (entry.symm.trans start))
  have budgetLeft := (sat.reachPost s (Reachable.refl s)).2 tr t n path
  have initial : remaining r (s.cpus c).control = limit := sat.initPre
  omega

def countedBranching (p : Platform) (d : DeviceSpec) (b : Binding) (c : CpuId) :=
  instrument .branching p d b c

theorem branchingErasure (p : Platform) (d : DeviceSpec) (b : Binding) (c : CpuId) :
    GhostErasure (branching p d b c).step (countedBranching p d b c) :=
  erase .branching p d b c

def branchingContract (p : Platform) (d : DeviceSpec) (b : Binding) (c : CpuId) :=
  limits .branching p d b c

/-- The bound of `VerifiedReturning` on the machine that also takes `asm goto`
branches. Each branch counts once; the assembly's instructions do not. -/
def VerifiedBranching (f : Fn) (r : Ranks) (limit : Nat) : Prop := Checked .branching f r limit

theorem verifiedBranching {f : Fn} {limit : Nat} (ok : checkBranching f r limit = true) :
    VerifiedBranching f r limit := sound .branching (Bool.and_eq_true_iff.mp ok).1

/-- Every counted prefix, including call returns and `asm goto` branches, fits
the entry bound. -/
theorem VerifiedBranching.bound {f : Fn} {limit n : Nat} {args : List Word} {rt : Rt}
    {tr : Trace} (proof : VerifiedBranching f r limit)
    (entry : enter f args rt = some (s.cpus c).control)
    (path : InstSteps (countedBranching p d b c) (s, 0) tr (t, n)) : n ≤ limit := by
  obtain ⟨x, start, all⟩ := proof args rt
  have sat := all p d b c s (Option.some.inj (entry.symm.trans start))
  have budgetLeft := (sat.reachPost s (Reachable.refl s)).2 tr t n path
  have initial : remaining r (s.cpus c).control = limit := sat.initPre
  omega

end Solver.EndToEnd.StepBound


/-! Step bounds for functions with inline assembly.

`VerifiedReturning` counts every resumed call as one step, an assembly
statement included. That reading of a statement is only meaningful when its
template runs once through to the next statement, so the templates are
restricted to `Isa.StraightTemplate`. An implementation must still bind each
statement to the instructions in the linked image. -/
namespace Solver.EndToEnd.StepBound
open Klean.Llvm Solver.Isa

def straightStatement (st : Klean.Llvm.Stmt) : Bool :=
  match st.body with
  | .call { callee := .asm template _, .. } => StraightTemplate.straight template
  | _ => true

/-- A `callbr` terminator chooses its successor in assembly, so its block
cannot be counted as one straight step through to a fixed successor. -/
def straightTerminator (t : Klean.Llvm.Term) : Bool :=
  match t with
  | .callbr _ _ _ => false
  | _ => true

def straightTemplates (f : Klean.Llvm.Fn) : Bool :=
  f.blocks.all fun b => b.body.all straightStatement && straightTerminator b.term

def VerifiedTemplates (f : Klean.Llvm.Fn) (r : Ranks) (limit : Nat) : Prop :=
  straightTemplates f = true ∧ VerifiedReturning f r limit

theorem verifiedTemplates {f : Klean.Llvm.Fn} {r : Ranks} {limit : Nat}
    (ok : (straightTemplates f && check f r limit) = true) : VerifiedTemplates f r limit := by
  obtain ⟨straight, bound⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨straight, verifiedReturning bound⟩

end Solver.EndToEnd.StepBound
