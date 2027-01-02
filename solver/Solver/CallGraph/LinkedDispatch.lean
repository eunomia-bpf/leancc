import Solver.CallGraph.Budget
import Solver.CallGraph.ReadOnly
import Solver.Certificate.LinkedPointer

/-! Bind ordered SSA imports to absolute pointers in a fixed-address ELF image.
Graph keys are entry addresses. The selector may change between loads. -/
namespace Solver.CallGraph.LinkedDispatch

open Solver.Core Solver.EndToEnd.LinkedBlock Solver.EndToEnd.LinkedPointer
open Klean.Llvm
open Klean.Llvm.Effect (Frame resume)

/-- Check the physical slot and its destination together, retaining duplicates.
The slot projection can also select a field from each record of an array. -/
def matchesImport (program : ReadOnly.Image) (caller : Nat) (call : Call)
    (slot : Nat → Nat) (rows : List Solver.EndToEnd.LinkedPointer.Row) : Bool :=
  -- The SSA call carries result type and arity. The graph checks the
  -- complete ABI key, including parameter types and extension attributes.
  !rows.isEmpty && (rows.all fun r => (program.lookup r.pc).any fun body =>
    body.fn.params.length == call.args.length &&
      match body.fn.ret, call.ret with
      | .void, none | .ptr, some .ptr => true
      | .i a, some (.i b) => a == b
      | _, _ => false) &&
  rows.map (fun r => (r.slot, r.pc)) ==
    (ReadOnly.choices program caller call).mapIdx (fun k pc => (slot k, pc))

variable {program : ReadOnly.Image} {caller : Nat} {call : Call} {g : Graph}
  {slot : Nat → Nat} {rows : List Solver.EndToEnd.LinkedPointer.Row}
  {file : Solver.Binary.Artifact.File} {img : Solver.Machine.Image.Image}
  {p : Platform} {M : MachineSemantics (platform p)} {init u : State p}

/-- Any stable execution from the loaded store suffices. In particular the
stability contract can be for a different slot from the one now selected. -/
theorem loadAt {prior : X86.Mem} {entry pc : Nat}
    (receipts : ∀ r ∈ rows, Receipt file img r)
    (ordered : matchesImport program caller call slot rows = true)
    (loaded : init.memory = mirror (store img prior))
    (stableRun : ContractSatisfied M init (stable p entry pc))
    (reach : Reachable M init u) {k : Nat} (lt : k < rows.length) :
    (ReadOnly.choices program caller call)[k]? = some ((pointer (slot k)).load u.memory 0) := by
  have pairs := beq_iff_eq.mp (Bool.and_eq_true_iff.mp ordered).2
  have pair := congrArg (fun xs => xs[k]?) pairs
  simp only [List.getElem?_map, List.getElem?_eq_getElem lt, Option.map_some,
    List.getElem?_mapIdx] at pair
  cases hit : (ReadOnly.choices program caller call)[k]? with
  | none => simp [hit] at pair
  | some j =>
    simp only [hit, Option.map_some, Option.some.injEq, Prod.mk.injEq] at pair
    have initial := ((receipts rows[k] (List.getElem_mem lt)).2 prior).2.1
    rw [pair.1, pair.2, ← loaded] at initial
    have kept := stable_of_frame (M := M) (Reachable M init) (.refl _) initial
      (fun s l t hr step => ⟨hr.step step, stableRun.stepGuar s l t hr step⟩)
    exact congrArg some (kept.reachPost u reach).symm

/-- A concrete load selects both the exact import and a write-free SCC row. -/
structure Resolved (program : ReadOnly.Image) (g : Graph) (caller : Nat)
    (call : Call) (k j : Nat) : Prop where
  selected : (ReadOnly.choices program caller call)[k]? = some j
  external : Effect.localCall call = false
  ordinary : memCall call = none
  callee : ∃ b target, program.lookup j = some b ∧ g.lookup j = some target ∧
    .write ∉ target.effects

theorem resolve {prior : X86.Mem} {entry pc : Nat} {r : Solver.CallGraph.Row} {name}
    (graph : check g = true) (row : g.lookup caller = some r) (quiet : .write ∉ r.effects)
    (external : Effect.localCall call = false)
    (ordinary : memCall call = none)
    (site : ReadOnly.accepts program caller r ⟨name, .call call⟩ = true)
    (receipts : ∀ r ∈ rows, Receipt file img r)
    (ordered : matchesImport program caller call slot rows = true)
    (loaded : init.memory = mirror (store img prior))
    (stableRun : ContractSatisfied M init (stable p entry pc))
    (reach : Reachable M init u) {k : Nat} (lt : k < rows.length) :
    Resolved program g caller call k ((pointer (slot k)).load u.memory 0) := by
  have hit := loadAt receipts ordered loaded stableRun reach lt
  exact ⟨hit, external, ordinary, (ReadOnly.resolveCall graph row quiet external site).2 _
    (List.mem_of_getElem? hit)⟩

/-- The loaded address enables an SSA invocation with the caller continuation
saved. The same callee has a write-exclusion contract from a fresh stack.
This relates dispatch keys only. It assumes no equivalence of function bodies. -/
theorem Resolved.invoke {k j : Nat} (resolved : Resolved program g caller call k j)
    (verified : ReadOnly.Verified program)
    {d : Solver.Machine.DeviceSpec} {c : CpuId} {s : ReadOnly.State p d}
    {f : Frame} {name rest} (current : (s.cpus c).arch.2.current = caller)
    (pc : (s.cpus c).control = .running f)
    (next : f.block.body = ⟨name, .call call⟩ :: rest)
    (bind : Klean.Llvm.Effect.Hardware.Binding) (args : List Word) (rt after : Rt) :
    ∃ x, ReadOnly.Transfer program c s .tau (ReadOnly.switch s c
      ⟨j, (caller, resume f rest after) :: (s.cpus c).arch.2.saved⟩ x) ∧
      ContractSatisfied (ReadOnly.machine program p d bind c) (ReadOnly.switch s c ⟨j, []⟩ x)
        (ReadOnly.contract program p d bind c) := by
  obtain ⟨b, _, found, _⟩ := resolved.callee
  obtain ⟨x, entry, sat⟩ := verified j b found p d bind c s args rt
  refine ⟨x, ?_, sat⟩
  rw [← current]
  exact .invoke after pc next resolved.external (current.symm ▸ List.mem_of_getElem? resolved.selected)
    found entry resolved.ordinary

open Klean.Llvm.Effect (enter)
open Budget (Code total reserve counted)

/-- A push spends one step and releases the difference between the maximum
reservation and this implementation's cost. The suffix starts a fresh counter
on the *pushed* stack, so its bound includes the pop and all older frames. -/
def Budgeted {d : Solver.Machine.DeviceSpec} (code : Code) (bind : Klean.Llvm.Effect.Hardware.Binding)
    (c : CpuId) (s : ReadOnly.State p d) (f : Frame) (rest : List Stmt)
    (call : Call) (j : Nat) (args : List Word) (rt after : Rt) : Prop :=
  let stk := (s.cpus c).arch.2
  let reserved := reserve code (ReadOnly.choices code.image stk.current call)
  ∃ b x, code.lookup j = some b ∧ b.limit ≤ reserved ∧ enter b.fn args rt = some x ∧
    let t := ReadOnly.switch s c ⟨j, (stk.current, resume f rest after) :: stk.saved⟩ x
    ReadOnly.Transfer code.image c s .tau t ∧
    (∀ n m, counted code bind c (s, n) .tau (t, m) ↔ m = n + 1) ∧
    total code c t + 1 + (reserved - b.limit) = total code c s ∧
    ∀ tr z n, InstSteps (counted code bind c) (t, 0) tr (z, n) →
      n + total code c z + 1 + (reserved - b.limit) ≤ total code c s

/-- The pointer load chooses the SSA entry key. This bounds selected SSA steps,
without assuming a correspondence between SSA and machine instruction counts. -/
theorem budgetAt {prior : X86.Mem} {entry pc : Nat} {code : Code}
    {d : Solver.Machine.DeviceSpec} {c : CpuId} {root s : ReadOnly.State p d}
    {bind : Klean.Llvm.Effect.Hardware.Binding} {limit : Nat} {f : Frame} {name rest}
    (receipts : ∀ r ∈ rows, Receipt file img r)
    (ordered : matchesImport code.image (s.cpus c).arch.2.current call slot rows = true)
    (loaded : init.memory = mirror (store img prior))
    (stableRun : ContractSatisfied M init (stable p entry pc))
    (reach : Reachable M init u) {k : Nat} (lt : k < rows.length)
    (verified : Budget.Verified code)
    (sat : ContractSatisfied (ReadOnly.machine code.image p d bind c) root
      (Budget.contract code p d bind c limit))
    (run : Reachable (ReadOnly.machine code.image p d bind c) root s)
    (here : (s.cpus c).control = .running f)
    (next : f.block.body = ⟨name, .call call⟩ :: rest)
    (external : Effect.localCall call = false)
    (ordinary : memCall call = none)
    (args : List Word) (rt after : Rt) :
    Budgeted code bind c s f rest call ((pointer (slot k)).load u.memory 0) args rt after := by
  let j := (pointer (slot k)).load u.memory 0
  have hit := loadAt receipts ordered loaded stableRun reach lt
  have dispatch := (sat.reachPost s run).2.1 f name call rest here next external ordinary
  obtain ⟨b, found, le, invoke⟩ := dispatch.2 j (List.mem_of_getElem? hit)
  obtain ⟨x, entered, push⟩ := invoke args rt after
  let stk := (s.cpus c).arch.2
  let t := ReadOnly.switch s c ⟨j, (stk.current, resume f rest after) :: stk.saved⟩ x
  obtain ⟨y, started, fresh⟩ := verified j b found args rt
  have same := Option.some.inj (started.symm.trans entered)
  subst y
  have cost : Budget.remaining code j x = b.limit := by
    have pre : total code c (ReadOnly.switch s c ⟨j, []⟩ x) = b.limit :=
      (fresh p d bind c s).initPre
    simpa [total, Budget.fuel, ReadOnly.switch, Solver.Machine.DMA.update] using pre
  let reserved := reserve code (ReadOnly.choices code.image stk.current call)
  have exactCost : total code c t + 1 + (reserved - b.limit) = total code c s := by
    cases callerHit : code.lookup (s.cpus c).arch.2.current with
    | none => simp [ReadOnly.choices, Code.lookup_image, callerHit] at hit
    | some callerBody =>
      simp only [t, total, Budget.fuel, ReadOnly.switch, Solver.Machine.DMA.update, ↓reduceIte, cost]
      simp [stk, reserved, here, Budget.remaining, callerHit, resume, Budget.cost, next,
        Budget.charge, external, ReadOnly.choices, Code.lookup_image] at le ⊢
      omega
  refine ⟨b, x, found, le, entered, push, ?_, exactCost, ?_⟩
  · intro n m
    exact ⟨fun step => (Budget.counted_iff sat run step).mpr (.inr push),
      fun inc => ⟨.inr push, .inr ⟨.inr push, inc⟩⟩⟩
  intro tr z n path
  have bound := (sat.reachPost t (run.step (.inr push))).2.2 tr z n path
  rw [← exactCost]
  exact Nat.add_le_add_right (Nat.add_le_add_right bound 1) _

end Solver.CallGraph.LinkedDispatch
