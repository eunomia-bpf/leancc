import Solver.Certificate.LinkedImage
import Solver.CallGraph.Match
import Solver.Flow.ReadOnly

namespace Solver.Certificate.LinkedFlow
open Solver.Core Solver.Machine.Image X86

def platform : Platform := { LinkedLeaf.platform with ControlState := Option Bool }
abbrev State := MachineState platform

def cpu (s : State) : Cpu := (s.cpus 0).arch
def context (s : State) : Option Bool := (s.cpus 0).control

def retire (s : State) (b : Cpu) (k : Option Bool) : State :=
  { s with cpus := fun j => if j = 0 then { s.cpus 0 with arch := b, control := k }
                           else s.cpus j }

/-- The table supplies only a length. The instruction and its control
transfer come from the fetched bytes, including at a callee return. -/
def issue (g : Code) (s : State) : Option State := do
  let nested ← context s
  let a := cpu s
  guard (!a.stopped)
  let bs ← g.lookup (a.rip.toNat, nested)
  let i ← decode (fetch s.memory a.rip.toNat bs.length)
  return retire s (X86.step ⟨i.op, bs.length⟩ a) (i.resume nested)

def machine (g : Code) : MachineSemantics platform :=
  ⟨fun s l t => l = .tau ∧ issue g s = some t⟩

def Bound (g : Code) (mem : PhysicalMemory) : Prop :=
  ∀ r ∈ g, fetch mem r.1.1 r.2.length = r.2

def invariant (g : Code) (s : State) : Prop :=
  Bound g s.memory ∧ ready g (cpu s) (context s)

def guarantee (stack : Bool) (s t : State) : Prop :=
  s.memory = t.memory ∧ frame stack (cpu s) (cpu t)

theorem progress {g : Code} {stack : Bool} {entry : Nat} {s : State}
    (ok : check g stack entry = true) (inv : invariant g s) :
    (context s = none ∧ issue g s = none) ∨
    ∃ t, issue g s = some t ∧ guarantee stack s t ∧ invariant g t := by
  obtain ⟨bound, live⟩ := inv
  cases ctx : context s with
  | none => exact .inl ⟨rfl, by simp [issue, ctx]⟩
  | some nested =>
    rw [ctx] at live
    obtain ⟨bs, found⟩ := Option.isSome_iff_exists.mp live.2.1
    have row : (((cpu s).rip.toNat, nested), bs) ∈ g := by
      obtain ⟨xs, ys, rfl, _⟩ := List.lookup_eq_some_iff.mp found
      simp
    have bytes : fetch s.memory (cpu s).rip.toNat bs.length = bs := bound _ row
    have checked := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 _ row
    simp only [checkRow, Bool.and_eq_true, BitVec.ofNat_toNat, BitVec.setWidth_eq] at checked
    obtain ⟨⟨_, _⟩, checked⟩ := checked
    cases dec : decode bs with
    | none => simp [dec] at checked
    | some i =>
      rw [dec] at checked
      obtain ⟨same, after⟩ := advance (cpu s) i bs.length live (legal_decode dec) checked
      let t := retire s (X86.step ⟨i.op, bs.length⟩ (cpu s)) (i.resume nested)
      refine .inr ⟨t, ?_, ⟨rfl, ?_⟩, bound, ?_⟩
      · simp [issue, ctx, live.1, guard, found, bytes, dec, t]
      · simpa [t, retire, cpu] using same
      · simpa [t, retire, cpu, context] using after

def summary (g : Code) (stack : Bool) : Solver.CallGraph.Summary platform Nat where
  rely _ _ := True
  contract entry init := {
    pre := fun s => invariant g s ∧ context s = some false ∧ (cpu s).rip.toNat = entry
    post := fun s => invariant g s ∧ s.memory = init.memory ∧
      (stack = false → (cpu s).mem = (cpu init).mem) ∧
      (context s = none ∨ ∃ t, issue g s = some t)
    rely := fun _ _ => True
    guarantee := guarantee stack
    traceSafe := fun _ => True }

theorem sound {g : Code} {stack : Bool} {entry : Nat} (ok : check g stack entry = true) :
    (summary g stack).Valid (machine g) := by
  intro x init pre _
  have one : ∀ s l t, invariant g s → (machine g).step s l t →
      guarantee stack s t ∧ invariant g t := by
    rintro s l t inv ⟨_, step⟩
    rcases progress ok inv with ⟨_, stop⟩ | ⟨u, edge, safe⟩
    · simp [stop] at step
    · cases Option.some.inj (edge.symm.trans step)
      exact safe
  have inductiveInv := Reachable.invariant_induction (M := machine g) (init := init)
    (Inv := fun s => invariant g s ∧ s.memory = init.memory ∧
      (stack = false → (cpu s).mem = (cpu init).mem))
    ⟨pre.1, rfl, fun _ => rfl⟩ (by
      rintro s l t ⟨inv, text, data⟩ edge
      obtain ⟨⟨code, mem⟩, next⟩ := one s l t inv edge
      refine ⟨next, code.symm.trans text, fun ro => ?_⟩
      rcases mem with same | ⟨push, _⟩
      · exact same.trans (data ro)
      · simp [ro] at push)
  refine ⟨pre, fun s l t path => fun edge => (one s l t (inductiveInv s path).1 edge).1,
    ?_, fun _ _ _ => trivial⟩
  intro s path
  obtain ⟨inv, text, data⟩ := inductiveInv s path
  refine ⟨inv, text, data, ?_⟩
  rcases progress ok inv with ⟨done, _⟩ | ⟨t, edge, _⟩
  · exact .inl done
  · exact .inr ⟨t, edge⟩

open Solver.Machine.Relocation

def Projects (l : LinkedImage.Layout) (g : Code) : Prop :=
  ∀ r ∈ g, LinkedImage.project l r.1.1 r.2.length = some r.2

theorem bound {g : Code} {l : LinkedImage.Layout} (values : Nat → BitVec 64)
    (valid : LinkedImage.valid l (fun _ => 0) = true) (span : Projects l g)
    (m : PhysicalMemory) : Bound g (load (patch l.img (l.fixes values)) m) := by
  rw [LinkedImage.valid_values l _ values] at valid
  obtain ⟨layout, clear⟩ := Bool.and_eq_true_iff.mp valid
  have ok := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp layout).1).1
  have sealed := (load_loaded (patch_check ok (l.fixes values)) m).sealed (LinkedLeaf.text l.img)
  have before : Sealed l.img (LinkedLeaf.text l.img) (load (patch l.img (l.fixes values)) m) := by
    intro a b h
    exact sealed a b ((sealedByte_untouched layout (avoids_sound clear) a).trans h)
  exact fun r hr => before.fetch_eq (span r hr)

def Verified (addr bias : Nat) (g : Code) (stack : Bool) : Prop :=
  (∀ s : State, context s = some false → (cpu s).stopped = false →
    (cpu s).rip.toNat = addr + bias → Bound g s.memory →
    ContractSatisfied (machine g) s ((summary g stack).contract (addr + bias) s)) ∧
  ∀ file l, LinkedImage.layout file bias = some l →
    LinkedImage.valid l (fun _ => 0) = true → Projects l g →
    ∀ (values : Nat → BitVec 64) (s : State), context s = some false →
      (cpu s).stopped = false → (cpu s).rip.toNat = addr + bias →
      let t := { s with memory := load (patch l.img (l.fixes values)) s.memory }
      ContractSatisfied (machine g) t ((summary g stack).contract (addr + bias) t)

theorem verified {addr bias : Nat} {g : Code} {stack : Bool}
    (ok : check g stack (addr + bias) = true) : Verified addr bias g stack := by
  have run : ∀ s : State, context s = some false → (cpu s).stopped = false →
      (cpu s).rip.toNat = addr + bias → Bound g s.memory →
      ContractSatisfied (machine g) s ((summary g stack).contract (addr + bias) s) := by
    intro s start live rip bytes
    apply sound ok (addr + bias) s _ trivial
    refine ⟨⟨bytes, ?_⟩, start, rip⟩
    rw [start]
    exact ⟨live, by simpa only [atKey, rip] using (Bool.and_eq_true_iff.mp ok).1, by simp⟩
  refine ⟨run, ?_⟩
  intro file l _ valid span values s start live rip
  exact run { s with memory := load (patch l.img (l.fixes values)) s.memory }
    start live rip (bound values valid span _)

/-- Search consumes length proposals only. There are at most two
contexts per offset and at most two new pending edges per visit. -/
def discover (l : LinkedImage.Layout) (width : Nat → Nat) (start extent budget : Nat) :
    Option (Bool × Code) := do
  let mut todo := [(start, false)]
  let mut g : Code := []
  let mut stack := false
  for _ in [:4 * budget + 2] do
    let (pc, nested) :: rest := todo | break
    todo := rest
    if (g.lookup (pc, nested)).isSome then continue
    let n := width pc
    guard (0 < n && n ≤ 15)
    let bs ← LinkedImage.project l pc n
    let i ← decode bs
    let next := pc + n
    let target := fun k : Val => (BitVec.ofNat 64 next + k).toNat
    let localPC := start ≤ pc && pc < start + extent
    guard (!localPC || next ≤ start + extent)
    g := ((pc, nested), bs) :: g
    match i with
    | .ret => continue
    | .jump k =>
      todo := (target k, nested) :: todo
      continue
    | .branch _ k => todo := (target k, nested) :: todo
    | .call k =>
      guard (!nested)
      stack := true
      todo := (target k, true) :: todo
    | .push _ =>
      guard (!nested)
      stack := true
    | _ => pure ()
    guard (!localPC || next < start + extent)
    todo := (next, nested) :: todo
  guard (todo.isEmpty && check g stack start)
  return (stack, g)

def codeOf (rows : List (Nat × Bool × List Nat)) : Code :=
  rows.map fun (pc, ctx, bs) => ((pc, ctx), bs.map UInt8.ofNat)

end Solver.Certificate.LinkedFlow

/-! Compare the memory effect of a selected SSA step with a linked
instruction. No matching of registers, outputs or elapsed steps is needed
for this property. Other CPUs and devices are outside the comparison. -/
namespace Solver.Certificate.LinkedRead
open Solver.Core Solver.Machine Solver.EndToEnd
open Klean.Llvm Klean.Llvm.Effect Klean.Llvm.Effect.Hardware

def Paired (f : Fn) (symbol : String) (addr bias : Nat) (bs : List UInt8) (rank : Nat) : Prop :=
  f.name = symbol ∧ ReadOnly.Verified f ∧ LinkedImage.Verified addr bias bs rank ∧
  ∀ (p : Platform) (d : DeviceSpec) (b : Binding) (c : CpuId)
    (s : System p d) (args : List Word) (rt : Rt),
    ∃ x, enter f args rt = some x ∧
    let init := setControl (p := DMA.platform p d) s c x
    ∀ (a z : System p d) l, Reachable (Hardware.machine p d b) init a →
      Step (DMA.platform p d) (Hardware.resolve b a c) (Handle p d b) c a l z →
    ∀ (u v : LinkedLeaf.State), LinkedLeaf.done u = false →
      (LinkedLeaf.cpu u).stopped = false → (LinkedLeaf.cpu u).rip.toNat = addr + bias →
      Image.fetch u.memory (addr + bias) bs.length = bs →
      Reachable LinkedLeaf.machine u v →
      ∀ R : PhysicalMemory → X86.Mem → Prop,
        R a.memory (LinkedLeaf.cpu u).mem → R z.memory (LinkedLeaf.cpu v).mem

theorem paired {f : Fn} {symbol : String} {addr bias rank : Nat} {bs : List UInt8}
    (ok : (f.name == symbol && ReadOnly.check f && LinkedLeaf.replay (addr + bias) bs rank) = true) :
    Paired f symbol addr bias bs rank := by
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨name, source⟩, bytes⟩ := ok
  have ro := ReadOnly.verified source
  have elf := LinkedImage.verified (addr := addr) (bias := bias) bytes
  refine ⟨name, ro, elf, ?_⟩
  intro p d b c s args rt
  obtain ⟨x, entry, sat⟩ := ro p d b c s args rt
  refine ⟨x, entry, ?_⟩
  intro init a z l reached step u v start live rip code path R before
  have unchanged := (sat.reachPost a reached l z step).1
  have run := elf.1.1 u start live rip code
  rw [unchanged, (run.reachPost v path).1.1]
  exact before

/-- Joint memory-effect certificate for arbitrary finite linked prefixes.
A CALL writes its return slot, so only the strict graph mode qualifies. -/
def FlowPaired (f : Fn) (symbol : String) (addr bias : Nat) (g : LinkedFlow.Code) : Prop :=
  f.name = symbol ∧ ReadOnly.Verified f ∧ LinkedFlow.Verified addr bias g false ∧
  ∀ (p : Platform) (d : DeviceSpec) (b : Binding) (c : CpuId)
    (s : System p d) (args : List Word) (rt : Rt),
    ∃ x, enter f args rt = some x ∧
    let init := setControl (p := DMA.platform p d) s c x
    ∀ (a z : System p d) l, Reachable (Hardware.machine p d b) init a →
      Step (DMA.platform p d) (Hardware.resolve b a c) (Handle p d b) c a l z →
    ∀ (u v : LinkedFlow.State), LinkedFlow.context u = some false →
      (LinkedFlow.cpu u).stopped = false → (LinkedFlow.cpu u).rip.toNat = addr + bias →
      LinkedFlow.Bound g u.memory → Reachable (LinkedFlow.machine g) u v →
      ∀ R : PhysicalMemory → X86.Mem → Prop,
        R a.memory (LinkedFlow.cpu u).mem → R z.memory (LinkedFlow.cpu v).mem

theorem flowPaired {f : Fn} {symbol : String} {addr bias : Nat} {g : LinkedFlow.Code}
    (ok : (f.name == symbol && ReadOnly.check f && LinkedFlow.check g false (addr + bias)) = true) :
    FlowPaired f symbol addr bias g := by
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨name, source⟩, bytes⟩ := ok
  have ro := ReadOnly.verified source
  have elf := LinkedFlow.verified (addr := addr) (bias := bias) bytes
  refine ⟨name, ro, elf, ?_⟩
  intro p d b c s args rt
  obtain ⟨x, entry, sat⟩ := ro p d b c s args rt
  refine ⟨x, entry, ?_⟩
  intro init a z l reached step u v start live rip code path R before
  have run := elf.1 u start live rip code
  rw [(sat.reachPost a reached l z step).1, (run.reachPost v path).2.2.1 rfl]
  exact before

end Solver.Certificate.LinkedRead
