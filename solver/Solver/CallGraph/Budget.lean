import Solver.CallGraph.ReadOnly
import Solver.Certificate.Cutpoint

/-! Selected CPU step bounds for emitted SSA with symbolic imports.
A call reserves one step for entry, the maximum budget of its possible
callees, and one step to pop. Only the current block suffix is charged.
An unknown import can take arbitrary steps, so cannot yield a finite bound. -/
namespace Solver.CallGraph.Budget
open Solver.Core Solver.Machine Klean.Llvm Klean.Llvm.Effect
open Klean.Llvm.Effect.Hardware Solver.EndToEnd.SSA
open Solver.EndToEnd.StepBound (Ranks credit)

structure Entry extends ReadOnly.Body where
  ranks : Ranks
  limit : Nat

inductive Code where
  | leaf (key : Nat) (entry : Entry)
  | fork (pivot : Nat) (left right : Code)

def Code.lookup (i : Nat) : Code → Option Entry
  | .leaf j b => if i == j then some b else none
  | .fork k a b => if i < k then a.lookup i else b.lookup i

/-- Erase all budget annotations before execution. -/
def Code.image : Code → ReadOnly.Image
  | .leaf i b => .leaf i b.toBody
  | .fork k a b => .fork k a.image b.image

theorem Code.lookup_image (code : Code) (i : Nat) :
    code.image.lookup i = (code.lookup i).map Entry.toBody := by
  induction code with
  | leaf => simp [image, ReadOnly.Image.lookup, lookup]
  | fork _ _ _ left right =>
    simp [image, ReadOnly.Image.lookup, lookup, left, right]; split <;> rfl

def reserve (code : Code) : List Nat → Nat
  | [] => 0
  | j :: js => max (((code.lookup j).map Entry.limit).getD 0) (reserve code js)

private theorem reserve_le {code : Code} {j : Nat} {dest : Entry} {js : List Nat}
    (target : j ∈ js) (hit : code.lookup j = some dest) : dest.limit ≤ reserve code js := by
  induction js with
  | nil => contradiction
  | cons i js ih =>
    rw [reserve]
    rcases List.mem_cons.mp target with rfl | mem
    · simpa only [hit, Option.map_some, Option.getD_some] using Nat.le_max_left dest.limit (reserve code js)
    exact Nat.le_trans (ih mem) (Nat.le_max_right ..)

def charge (code : Code) (b : Entry) (st : Stmt) : Nat :=
  match st.body with
  | .call a => if localCall a then 1 else reserve code (b.targets a) + 2
  | _ => 1

def cost (code : Code) (b : Entry) (blk : Block) : Nat :=
  (blk.body.map (charge code b)).sum + 1 + credit b.ranks blk.label

def stmtOK (g : Graph) (code : Code) (r : Row) (b : Entry) (st : Stmt) : Bool :=
  match st.body with
  | .extram .. => false
  | .call a =>
    let js := b.targets a
    let compatible := r.sites.any fun site => ReadOnly.matchesSite js site && checkSite g r site
    localCall a || ((memCall a).isNone && (!js.isEmpty && compatible) &&
      js.all fun j => (g.lookup j).any fun dest => decide (dest.rank < r.rank) &&
        (code.lookup j).any fun callee => match a.callee with
          | .fn name => callee.fn.name == name && js.length == 1
          | .indirect (.reg _) => true
          | _ => false)
  | _ => true

def edges (code : Code) (b : Entry) (blk : Block) : Bool :=
  (targets blk.term).all fun dst =>
    (b.fn.blocks.find? fun x => x.label == dst).any fun x =>
      cost code b x ≤ credit b.ranks blk.label

def blockOK (g : Graph) (code : Code) (r : Row) (b : Entry) (blk : Block) : Bool :=
  (localTerm blk.term && edges code b blk) && blk.body.all (stmtOK g code r b)

def checkPart (g : Graph) (code : Code) : Code → Bool
  | .fork _ a b => checkPart g code a && checkPart g code b
  | .leaf i b => (g.lookup i).any fun r =>
    (r.implementation == b.implementation &&
      (b.fn.blocks.find? fun x => x.label == "entry").any fun x => cost code b x == b.limit) &&
    b.fn.blocks.all (blockOK g code r b)

variable {g : Graph} {code part : Code} {i : Nat} {b : Entry}

theorem combine {a b : Code} (k : Nat) (left : checkPart g code a = true)
    (right : checkPart g code b = true) : checkPart g code (.fork k a b) = true :=
  Bool.and_eq_true_iff.mpr ⟨left, right⟩

private def valid (g : Graph) (code : Code) (i : Nat) : Control → Prop
  | .running f => ∃ b r, code.lookup i = some b ∧ g.lookup i = some r ∧ f.fn = b.fn ∧
      b.fn.blocks.all (blockOK g code r b) = true ∧ blockOK g code r b f.block = true
  | _ => True

def remaining (code : Code) (i : Nat) : Control → Nat
  | .running f => ((code.lookup i).map fun b => cost code b f.block).getD 0
  | _ => 0

private theorem start (ok : checkPart g code part = true) (found : part.lookup i = some b)
    (same : code.lookup i = some b) (args : List Word) (rt : Rt) :
    ∃ x r, enter b.fn args rt = some x ∧ g.lookup i = some r ∧
      valid g code i x ∧ remaining code i x = b.limit := by
  induction part with
  | fork k a b left right =>
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp ok
    simp only [Code.lookup] at found
    split at found
    · exact left ha found
    exact right hb found
  | leaf k e =>
    simp [Code.lookup] at found
    obtain ⟨rfl, rfl⟩ := found
    simp only [checkPart, Option.any_eq_true, Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨r, row, ⟨_, blk, entry, eq⟩, all⟩ := ok
    exact ⟨.running ⟨_, blk, entryState e.fn args rt⟩, r, by simp [enter, entry], row,
      ⟨_, r, same, row, rfl, all, List.all_eq_true.mp all _ (List.mem_of_find?_eq_some entry)⟩,
      by simp [remaining, same, eq]⟩

private def drops (g : Graph) (code : Code) (i : Nat) (f : Frame) (x : Control) : Prop :=
  valid g code i x ∧ remaining code i x < remaining code i (.running f)

private def decreases (g : Graph) (code : Code) (i : Nat) (f : Frame) : Outcome → Prop
  | .tau x => drops g code i f x
  | .ret v => drops g code i f (.halted v)
  | .vis _ k => ∀ res, drops g code i f (k res)

private theorem descent {f : Frame} (addr : Resolve) (ok : valid g code i (.running f)) :
    decreases g code i f (next addr f) := by
  obtain ⟨b, r, found, row, fn, all, here⟩ := ok
  obtain ⟨edge, body⟩ := Bool.and_eq_true_iff.mp here
  have bad (why : String) : drops g code i f (.faulted why) := by
    refine ⟨trivial, ?_⟩
    simp [remaining, found, cost]
    <;> omega
  unfold next
  split
  · split
    · exact fun _ => bad _
    dsimp only
    split
    · exact fun _ => bad _
    · refine ⟨trivial, ?_⟩
      simp [remaining, found, cost]
      <;> omega
    · rename_i dest dispatch
      rw [fn]
      split
      · exact fun _ => bad _
      · rename_i blk hit
        have le := List.all_eq_true.mp (Bool.and_eq_true_iff.mp edge).2 dest (jump dispatch)
        simp only [hit, Option.any_some, decide_eq_true_eq] at le
        refine ⟨⟨b, r, found, row, rfl, all, List.all_eq_true.mp all _
          (List.mem_of_find?_eq_some hit)⟩, ?_⟩
        simp only [remaining, found, Option.map_some, Option.getD_some]
        exact Nat.lt_of_le_of_lt le (by unfold cost; omega)
  · rename_i st rest eq
    have pos : 0 < charge code b st := by
      unfold charge
      split
      · split <;> omega
      · decide
    have tail (t : Rt) : drops g code i f (resume f rest t) := by
      rw [eq, List.all_cons, Bool.and_eq_true] at body
      refine ⟨⟨b, r, found, row, fn, all, Bool.and_eq_true_iff.mpr ⟨edge, body.2⟩⟩, ?_⟩
      simp [remaining, found, resume, cost, eq]
      <;> omega
    dsimp only
    split
    · split
      · exact tail _
      · exact fun _ => bad _
    · split <;> repeat' first
        | exact fun _ => bad _
        | exact tail _
        | exact bad _
        | (intro res; cases res <;> dsimp only)
        | split

open ReadOnly (Stack stacked State machine Transfer)
open ReadOnly (switch)

def fuel (code : Code) (stk : Stack) (x : Control) : Nat :=
  remaining code stk.current x +
    (stk.saved.map fun y => remaining code y.1 y.2 + 1).sum

private def inv (g : Graph) (code : Code) (stk : Stack) (x : Control) : Prop :=
  valid g code stk.current x ∧ ∀ k y, (k, y) ∈ stk.saved → valid g code k y

variable {p : Platform} {d : DeviceSpec} {bind : Hardware.Binding} {c : CpuId}
  {s t : State p d} {l : Label}

/-- A push consumes at least one rank. Keeping the entire chain lets a
pop restore the caller's rank even when the callee skipped several ranks. -/
private inductive Fits (g : Graph) : Nat → Stack → Prop where
  | root {i r} : g.lookup i = some r → Fits g r.rank ⟨i, []⟩
  | push {limit} {stk : Stack} {j x r dest} : Fits g limit stk →
      g.lookup stk.current = some r → g.lookup j = some dest → dest.rank < r.rank →
      Fits g limit ⟨j, (stk.current, x) :: stk.saved⟩

private theorem Fits.bound {limit : Nat} {stk : Stack} (h : Fits g limit stk) :
    ∃ r, g.lookup stk.current = some r ∧ r.rank + stk.saved.length ≤ limit := by
  induction h with
  | root row => exact ⟨_, row, Nat.le_refl _⟩
  | push _ row target lt ih =>
    obtain ⟨r, lookup, le⟩ := ih
    cases Option.some.inj (lookup.symm.trans row)
    exact ⟨_, target, by simp only [List.length_cons]; omega⟩

private theorem Fits.pop {limit i x tail} {stk : Stack} (h : Fits g limit stk)
    (top : stk.saved = (i, x) :: tail) : Fits g limit ⟨i, tail⟩ := by
  cases h with
  | root => contradiction
  | push prev _ _ _ =>
    cases top
    exact prev

private theorem transfer (ok : checkPart g code code = true)
    (h : inv g code (s.cpus c).arch.2 (s.cpus c).control)
    (step : Transfer code.image c s l t) :
    inv g code (t.cpus c).arch.2 (t.cpus c).control ∧
    fuel code (t.cpus c).arch.2 (t.cpus c).control <
      fuel code (s.cpus c).arch.2 (s.cpus c).control ∧
    ∀ limit, Fits g limit (s.cpus c).arch.2 → Fits g limit (t.cpus c).arch.2 := by
  obtain ⟨cur, saved⟩ := h
  cases step with
  | pop pc top =>
    rw [top] at saved
    simp only [inv, switch, DMA.update, ↓reduceIte, fuel, pc, top, remaining,
      List.map_cons, List.sum_cons]
    refine ⟨⟨saved _ _ List.mem_cons_self, fun i u mem =>
      saved i u (List.mem_cons_of_mem _ mem)⟩, by omega, ?_⟩
    exact fun _ fit => fit.pop top
  | external pc call ext missing =>
    rw [pc] at cur
    obtain ⟨b, r, found, _, _, _, here⟩ := cur
    simp [ReadOnly.choices, Code.lookup_image, found] at missing
    simp [blockOK, call, stmtOK, ext, missing] at here
  | invoke after pc call ext target callee entry =>
    rw [pc] at cur
    obtain ⟨b, r, found, row, fn, all, here⟩ := cur
    simp [ReadOnly.choices, Code.lookup_image, found] at target
    rw [Code.lookup_image, Option.map_eq_some_iff] at callee
    obtain ⟨dest, hit, rfl⟩ := callee
    have le := reserve_le target hit
    simp only [blockOK, call, List.all_cons, Bool.and_eq_true] at here
    obtain ⟨u, _, entered, _, initial, limit⟩ := start ok hit hit _ _
    cases Option.some.inj (entry.symm.trans entered)
    simp only [inv, switch, DMA.update, ↓reduceIte, fuel, pc, limit]
    refine ⟨⟨initial, ?_⟩, ?_, ?_⟩
    · intro k z mem
      rcases List.mem_cons.mp mem with eq | tail
      · cases eq
        exact ⟨_, r, found, row, fn, all, Bool.and_eq_true_iff.mpr
          ⟨Bool.and_eq_true_iff.mpr here.1, here.2.2⟩⟩
      exact saved k z tail
    · simp [remaining, resume, found, cost, call, charge, ext]
      <;> omega
    · have checked := here.2.1
      simp only [stmtOK, ext, Bool.false_or, Bool.and_eq_true] at checked
      have edge := List.all_eq_true.mp checked.2 _ target
      simp only [Option.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at edge
      obtain ⟨_, lookup, lt, _⟩ := edge
      exact fun _ fit => .push fit row lookup lt

private theorem cpu {s t : System p d} (run : selected bind c s l t)
    (v : valid g code i (s.cpus c).control) :
    valid g code i (t.cpus c).control ∧
    remaining code i (t.cpus c).control < remaining code i (s.cpus c).control := by
  cases run with
  | tau f x pc h | ret f x pc h =>
    rw [pc] at v ⊢
    have ok := descent (Hardware.resolve bind s c) v
    rw [h] at ok
    simp only [setControl, ↓reduceIte]
    exact ok
  | vis u f req k res l pc h _ =>
    rw [pc] at v ⊢
    have ok := descent (Hardware.resolve bind s c) v
    rw [h] at ok
    simp only [setControl, ↓reduceIte]
    exact ok res

def active (code : Code) (bind : Hardware.Binding) (c : CpuId)
    (s : State p d) (l : Label) (t : State p d) : Prop :=
  (Interleave (stacked p) d bind s l t ∧ selected bind c s l t) ∨ Transfer code.image c s l t

def total (code : Code) (c : CpuId) (s : State p d) : Nat :=
  fuel code (s.cpus c).arch.2 (s.cpus c).control

private def holdsAt (g : Graph) (code : Code) (c : CpuId) (s : State p d) :=
  inv g code (s.cpus c).arch.2 (s.cpus c).control

private theorem advance (ok : checkPart g code code = true)
    (h : holdsAt g code c s) (run : active code bind c s l t) :
    holdsAt g code c t ∧ total code c t < total code c s := by
  rcases run with ⟨hw, run⟩ | run
  · have same := ReadOnly.arch hw c
    obtain ⟨v, lt⟩ := cpu run h.1
    simp only [holdsAt, total, inv, fuel, same]
    exact ⟨⟨v, h.2⟩, Nat.add_lt_add_right lt _⟩
  exact (transfer ok h run).imp_right And.left

def counted (code : Code) (bind : Hardware.Binding) (c : CpuId)
    (a : State p d × Nat) (l : Label) (z : State p d × Nat) : Prop :=
  (machine code.image p d bind c).step a.1 l z.1 ∧
    (((z.1.cpus c).control = (a.1.cpus c).control ∧
      (z.1.cpus c).arch = (a.1.cpus c).arch ∧ z.2 = a.2) ∨
    (active code bind c a.1 l z.1 ∧ z.2 = a.2 + 1))

theorem erasure (code : Code) (p : Platform) (d : DeviceSpec) (bind : Hardware.Binding) (c : CpuId) :
    GhostErasure (machine code.image p d bind c).step (counted code bind c) where
  sound _ _ _ _ _ h := h.1
  complete s n l t h := by
    rcases h with hw | call
    · rcases Solver.EndToEnd.SSA.frame hw c with same | run
      · exact ⟨n, .inl hw, .inl ⟨same, ReadOnly.arch hw c, rfl⟩⟩
      exact ⟨n+1, .inl hw, .inr ⟨.inl ⟨hw, run⟩, rfl⟩⟩
    exact ⟨n+1, .inr call, .inr ⟨.inr call, rfl⟩⟩

private theorem budget {a z : State p d × Nat} {tr : Trace}
    (ok : checkPart g code code = true) (path : InstSteps (counted code bind c) a tr z)
    (init : holdsAt g code c a.1) :
    z.2 + total code c z.1 ≤ a.2 + total code c a.1 := by
  induction path with
  | refl => exact Nat.le_refl _
  | step h _ ih =>
    rcases h.2 with ⟨eq, arch, same⟩ | ⟨run, inc⟩
    · have tail := ih (by unfold holdsAt; rwa [eq, arch])
      unfold total at *
      rwa [same, eq, arch] at tail
    obtain ⟨after, lt⟩ := advance ok init run
    have tail := ih after
    omega

/-- Exclude a spurious bound obtained by blocking on a call. At every
reachable non-scalar call, every symbolic choice can actually enter its
implementation, with arbitrary arguments and a saved continuation. -/
def Dispatch (code : Code) (c : CpuId) (s : State p d) : Prop :=
  ∀ (f : Frame) name a rest, (s.cpus c).control = .running f →
    f.block.body = ⟨name, .call a⟩ :: rest → localCall a = false → memCall a = none →
    let js := ReadOnly.choices code.image (s.cpus c).arch.2.current a
    js ≠ [] ∧ ∀ j ∈ js, ∃ b, code.lookup j = some b ∧ b.limit ≤ reserve code js ∧
      ∀ args rt after, ∃ x, enter b.fn args rt = some x ∧
        Transfer code.image c s .tau (switch s c ⟨j,
          ((s.cpus c).arch.2.current, resume f rest after) :: (s.cpus c).arch.2.saved⟩ x)

private theorem dispatch (ok : checkPart g code code = true)
    (h : holdsAt g code c s) : Dispatch code c s := by
  intro f name a rest pc call ext ordinary js
  have cur := h.1
  rw [pc] at cur
  obtain ⟨b, r, found, _, _, _, here⟩ := cur
  have eq : js = b.targets a := by simp [js, ReadOnly.choices, Code.lookup_image, found]
  simp only [blockOK, call, List.all_cons, Bool.and_eq_true, stmtOK, ext, Bool.false_or] at here
  obtain ⟨⟨_, nonempty, _⟩, all⟩ := here.2.1
  refine ⟨by simpa [eq] using nonempty, fun j target => ?_⟩
  have hit := List.all_eq_true.mp all j (eq ▸ target)
  simp only [Option.any_eq_true, Bool.and_eq_true] at hit
  obtain ⟨_, _, _, dest, lookup, _⟩ := hit
  refine ⟨dest, lookup, reserve_le target lookup, fun args rt after => ?_⟩
  obtain ⟨x, _, entry, _⟩ := start ok lookup lookup args rt
  exact ⟨x, entry, .invoke (b := dest.toBody) after pc call ext target
    (by simp [Code.lookup_image, lookup]) entry ordinary⟩

def contract (code : Code) (p : Platform) (d : DeviceSpec) (bind : Hardware.Binding)
    (c : CpuId) (limit : Nat) : Contract (DMA.platform (platform (stacked p)) d) where
  pre s := total code c s = limit
  post s := (∀ l t, active code bind c s l t →
      total code c t < total code c s) ∧
    Dispatch code c s ∧ ∀ tr t n, InstSteps (counted code bind c) (s, 0) tr (t, n) →
      n + total code c t ≤ total code c s
  rely _ _ := True
  guarantee s t := total code c t ≤ total code c s
  traceSafe _ := True

def Verified (code : Code) : Prop :=
  ∀ i b, code.lookup i = some b → ∀ (args : List Word) (rt : Rt),
    ∃ x, enter b.fn args rt = some x ∧
      ∀ (p : Platform) (d : DeviceSpec) (bind : Hardware.Binding) (c : CpuId) (s : State p d),
      ContractSatisfied (machine code.image p d bind c) (switch s c ⟨i, []⟩ x)
        (contract code p d bind c b.limit)

private theorem preserve (ok : checkPart g code code = true) (good : holdsAt g code c s)
    (step : (machine code.image p d bind c).step s l t) :
    holdsAt g code c t ∧ total code c t ≤ total code c s ∧
      ∀ limit, Fits g limit (s.cpus c).arch.2 → Fits g limit (t.cpus c).arch.2 := by
  rcases step with hw | call
  · rcases Solver.EndToEnd.SSA.frame hw c with same | run
    · simp only [holdsAt, total, same, ReadOnly.arch hw c]
      exact ⟨good, Nat.le_refl _, fun _ h => h⟩
    obtain ⟨next, lt⟩ := advance ok good (bind := bind) (.inl ⟨hw, run⟩)
    exact ⟨next, Nat.le_of_lt lt, fun _ h => by rwa [ReadOnly.arch hw c]⟩
  obtain ⟨next, lt, keep⟩ := transfer ok good call
  exact ⟨next, Nat.le_of_lt lt, keep⟩

theorem verified (ok : checkPart g code code = true) : Verified code := by
  intro i b found args rt
  obtain ⟨x, _, entry, _, v, eq⟩ := start ok found found args rt
  refine ⟨x, entry, ?_⟩
  intro p d bind c s
  let init := switch s c ⟨i, []⟩ x
  have initOK : holdsAt g code c init := by
    simpa [init, switch, DMA.update, holdsAt, inv] using v
  have holds := Reachable.invariant_induction (M := machine code.image p d bind c) initOK
    (fun _ _ _ h run => (preserve ok h run).1)
  refine ⟨by simp [contract, switch, DMA.update, total, fuel, eq],
    fun u l t reach run => (preserve ok (holds u reach) run).2.1, ?_, fun _ _ _ => trivial⟩
  intro u reach
  exact ⟨fun _ _ run => (advance ok (holds u reach) run).2, dispatch ok (holds u reach),
    fun _ _ _ path => by simpa using budget ok path (holds u reach)⟩

/-- Number of suspended continuations, excluding the currently executing
body. This concerns symbolic SSA imports, independent of stack byte layout. -/
def DepthVerified (g : Graph) (code : Code) : Prop :=
  ∀ i b, code.lookup i = some b → ∀ (args : List Word) (rt : Rt),
    ∃ r x, g.lookup i = some r ∧ enter b.fn args rt = some x ∧
      ∀ (p : Platform) (d : DeviceSpec) (bind : Hardware.Binding) (c : CpuId) (s u : State p d),
      Reachable (machine code.image p d bind c) (switch s c ⟨i, []⟩ x) u →
        (u.cpus c).arch.2.saved.length ≤ r.rank

theorem depthVerified (ok : checkPart g code code = true) : DepthVerified g code := by
  intro i b found args rt
  obtain ⟨x, r, entry, row, v, _⟩ := start ok found found args rt
  refine ⟨r, x, row, entry, ?_⟩
  intro p d bind c s u reach
  let init := switch s c ⟨i, []⟩ x
  have initial : holdsAt g code c init ∧ Fits g r.rank (init.cpus c).arch.2 := by
    simp [init, switch, DMA.update, holdsAt, inv]
    exact ⟨v, .root row⟩
  have invStep := Reachable.invariant_induction (M := machine code.image p d bind c)
    (Inv := fun t => holdsAt g code c t ∧ Fits g r.rank (t.cpus c).arch.2) initial (by
      rintro a l z ⟨good, fit⟩ step
      obtain ⟨next, _, keep⟩ := preserve ok good step
      exact ⟨next, keep _ fit⟩)
  obtain ⟨_, _, le⟩ := (invStep u reach).2.bound
  omega

/-- The counter cannot silently skip an invocation or an ordinary
selected CPU step, even if the transition label is silent. -/
theorem counted_iff {init : State p d} {n m limit : Nat}
    (sat : ContractSatisfied (machine code.image p d bind c) init
      (contract code p d bind c limit))
    (reach : Reachable (machine code.image p d bind c) init s)
    (step : counted code bind c (s, n) l (t, m)) :
    m = n + 1 ↔ active code bind c s l t := by
  rcases step.2 with ⟨same, arch, eq⟩ | ⟨run, inc⟩
  · change (t.cpus c).control = (s.cpus c).control at same
    change (t.cpus c).arch = (s.cpus c).arch at arch
    change m = n at eq
    constructor
    · intro h
      omega
    intro run
    have lt := (sat.reachPost s reach).1 l t run
    simp [total, same, arch] at lt
  exact ⟨fun _ => run, fun _ => inc⟩

/-- An entry bound is independent of other CPUs' steps and of eventual
return. The saved continuations are included even on an unfinished call. -/
theorem bound {init : State p d} {tr : Trace} {n limit : Nat}
    (sat : ContractSatisfied (machine code.image p d bind c) init
      (contract code p d bind c limit))
    (path : InstSteps (counted code bind c) (init, 0) tr (t, n)) : n ≤ limit := by
  have le := (sat.reachPost init (.refl init)).2.2 tr t n path
  have eq : total code c init = limit := sat.initPre
  omega

/-- A caller with other open effects can use a bound for each member of
one import. These obligations concern fresh invocations on the same image. -/
def Discharged (code : Code) (uses : List ReadOnly.Use) : Prop :=
  ∀ u ∈ uses, u.slots ≠ [] ∧ ∀ j ∈ u.slots, ∃ b, code.lookup j = some b ∧
    ∀ (args : List Word) (rt : Rt), ∃ x, enter b.fn args rt = some x ∧
    ∀ (p : Platform) (d : DeviceSpec) (bind : Hardware.Binding) (c : CpuId)
      (s : State p d) (name : String) (rest : List Assumption) (goal : Prop),
      (AllAssumptionsHold (Solver.EndToEnd.requiresContract (machine code.image p d bind c)
        (switch s c ⟨j, []⟩ x) name (contract code p d bind c b.limit) :: rest) → goal) →
      AllAssumptionsHold rest → goal

theorem discharge {uses : List ReadOnly.Use} (proof : Verified code)
    (ok : uses.all (ReadOnly.ready g code.image) = true) : Discharged code uses := by
  intro u mem
  obtain ⟨nonempty, all⟩ := Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok u mem)).2
  refine ⟨by simpa using nonempty, fun j h => ?_⟩
  have hit := List.all_eq_true.mp all j h
  rw [Code.lookup_image, Option.isSome_map] at hit
  obtain ⟨b, found⟩ := Option.isSome_iff_exists.mp hit
  refine ⟨b, found, fun args rt => ?_⟩
  obtain ⟨x, entry, sat⟩ := proof j b found args rt
  exact ⟨x, entry, fun p d bind c s _ _ _ caller =>
    Solver.EndToEnd.discharge caller (sat p d bind c s)⟩

end Solver.CallGraph.Budget
