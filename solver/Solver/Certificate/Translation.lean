import Lean
import Solver.Certificate.LinkedOperand
import Solver.Certificate.LinkedStack
import Solver.Binary.Artifact
import Solver.Core.Simulation
import Solver.CallGraph.Match

/-! Translation validation for scalar returns. The binary takes individual
fetch/decode steps. The emitted machine can stutter or run to the next
conditional branch or return. Neither side may hide a visible effect. -/
namespace Solver.Certificate.Translation
open Solver.Core Solver.EndToEnd.Simulation Solver.Certificate.LinkedValue
open Klean.Llvm
namespace SSA
open Klean.Llvm.Effect

abbrev State := Effect.State port
def control (s : State) : Control := (s.cpus 0).control
def set (s : State) (c : Control) : State := setControl (p := port) s 0 c
def resolve : Resolve := fun _ _ _ => none
def source := Effect.machine port resolve (fun _ _ _ _ _ _ => False) 0

theorem deterministic (a : State) (l : Label) (b : State) (k : Label) (c : State)
    (x : source.step a l b) (y : source.step a k c) : b = c := by
  cases x <;> cases y <;> simp_all <;> grind

def result (s : State) : Option Nat :=
  match control s with
  | .halted (.word n) => some n
  | _ => none

def summaryFor (src : MachineSemantics (platform port)) : Solver.CallGraph.Summary (platform port) Nat where
  rely n s := ∃ z, Reachable src s z ∧ control z = .halted (.word n)
  contract n _ := observed result (fun _ => True) (fun x => ∀ v, x = some v → v = n)
    (fun _ _ => True) (fun _ => True)

abbrev summary := summaryFor source

theorem validFor {r : Resolve} {h : Handler port}
    (det : ∀ a l b k c, (Effect.machine port r h 0).step a l b →
      (Effect.machine port r h 0).step a k c → b = c) :
    (summaryFor (Effect.machine port r h 0)).Valid (silent (Effect.machine port r h 0)) := by
  rintro n s _ ⟨z, ⟨_, run⟩, halt⟩
  have stop (a : State) (res : result a = some n) : ∀ l t, ¬(Effect.machine port r h 0).step a l t := by
    intro l t edge
    cases edge <;> simp_all [result, control]
  refine ⟨trivial, fun _ _ _ _ _ => trivial, ?_, fun _ _ _ => trivial⟩
  intro t path v value
  obtain ⟨_, pre⟩ := silent_reachable path
  obtain ⟨_, rest⟩ := suffix det (stop z (by simp [result, halt])) run pre
  change result t = some v at value
  cases rest with
  | refl => simpa [result, halt] using value.symm
  | step first _ =>
    cases first <;> simp_all [result, control]

theorem valid : summary.Valid (silent source) := validFor deterministic

/-- The bit is the value of the live SSA selector. Unconditional jumps
(including a jump into a phi block) are internal to a segment. -/
inductive End where
  | branch (taken : Bool)
  | ret
  deriving DecidableEq, Repr

def boundary (f : Frame) : Option End :=
  match f.block.body, f.block.term with
  | [], .cbr c _ _ => (evalVal f.rt 1 c).map (fun v => .branch (v != 0))
  | [], .ret (some _) => some .ret
  | _, _ => none

def advance (goal : End) : Nat → Control → Option Control
  | 0, _ => none
  | fuel + 1, .running f =>
    match next resolve f with
    | .tau t => match boundary f with
      | some e => if e = goal then some t else none
      | none => advance goal fuel t
    | .ret v => if boundary f = some goal then some (.halted v) else none
    | .vis .. => none
  | _, _ => none

theorem advance_sound {goal fuel x y} (ok : advance goal fuel x = some y)
    (s : State) (start : control s = x) :
    ∃ t, control t = y ∧ (silent source).step s .tau t := by
  induction fuel generalizing x s with
  | zero => contradiction
  | succ fuel ih =>
    cases x with
    | halted | faulted => contradiction
    | running f =>
      simp only [advance] at ok
      cases h : next resolve f with
      | vis => simp [h] at ok
      | ret v =>
        simp only [h] at ok
        split at ok <;> try contradiction
        cases ok
        exact ⟨_, by simp [control, setControl], rfl, 1, Steps.single (.ret s f v start h)⟩
      | tau u =>
        have edge : source.step s .tau (set s u) := .tau s f u start h
        have ctrl : control (set s u) = u := by simp [control, set, setControl]
        simp only [h] at ok
        cases b : boundary f with
        | some e =>
          simp only [b] at ok
          split at ok <;> try contradiction
          cases ok
          exact ⟨_, ctrl, rfl, 1, Steps.single edge⟩
        | none =>
          simp only [b] at ok
          obtain ⟨t, last, _, n, path⟩ := ih ok _ ctrl
          exact ⟨t, last, rfl, n+1, by rw [List.replicate_succ]; exact .step edge path⟩

end SSA

open Solver.Binary (Slice Bound)
open Solver.Machine.Image Solver.Machine.Arch.X86
open Klean.Llvm.Effect (Control)

def output (w : Nat) (s : System) : Option Nat :=
  if (widths s).isEmpty then some (maskU w ((arch s).isa.regs.get .rax).toNat) else none

def agree (w : Nat) (s : System) (u : SSA.State) := output w s = SSA.result u

/-- At a conditional transfer compare the actual flag test to the next
live SSA condition. Only direct polarity is proposed here. -/
def sync (fuel : Nat) (a : X86.Cpu) (x : Control) (op : X86.Op) : Option Control :=
  match op with
  | .jcc cc _ => SSA.advance (.branch (cc.eval a.flags)) fuel x
  | .ret => SSA.advance .ret fuel x
  | _ => some x

def cut (fuel : Nat) (s : System) (u v : SSA.State) : Prop :=
  ∃ n ns i, widths s = n :: ns ∧
    Solver.Binary.decode (fetch s.memory (arch s).isa.rip.toNat n) = some (.user i) ∧
    sync fuel (arch s).isa (SSA.control u) i.op = some (SSA.control v)

theorem sync_sound {fuel a x op y} (ok : sync fuel a x op = some y)
    (s : SSA.State) (start : SSA.control s = x) :
    ∃ t, SSA.control t = y ∧ (silent SSA.source).step s .tau t := by
  unfold sync at ok
  split at ok
  · exact SSA.advance_sound ok s start
  · exact SSA.advance_sound ok s start
  · cases ok
    exact ⟨s, start, rfl, 0, .refl _⟩

def finished (w : Nat) (sp dst : X86.Val) (a : X86.Cpu) (x : Control) : Option Nat := do
  let .halted (.word v) := x | none
  guard (a.rip == dst && a.regs.get .rsp == sp + 8 && maskU w (a.regs.get .rax).toNat == v)
  return v

/-- Search follows architectural RIP, never the order of the disassembly.
Return the schedule of widths for the instruction port and the SSA value. -/
def replay (g : List Slice) (w fuel : Nat) (sp dst : X86.Val) :
    Nat → X86.Cpu → Control → Option (List Nat × Nat)
  | 0, _, _ => none
  | n+1, a, x => do
    let .running _ := x | none
    let b ← g.find? (fun b => b.pc == a.rip.toNat)
    let .user i ← Solver.Binary.decode b.bytes | none
    let c := X86.step i a
    guard (!a.stopped && !c.stopped && c.mem.bytes == a.mem.bytes)
    let y ← sync fuel a x i.op
    let res ← (if i.op = .ret then (finished w sp dst c y).map ([], ·)
      else replay g w fuel sp dst n c y)
    return (b.bytes.length :: res.1, res.2)

def returned (sp dst : X86.Val) (z : System) : Prop :=
  (arch z).isa.rip = dst ∧ (arch z).isa.regs.get .rsp = sp + 8

def Witness (sp dst : X86.Val) (w n v : Nat) (guardAt : System → SSA.State → SSA.State → Prop)
    (s : System) (u : SSA.State) : Prop :=
  Alignment machine SSA.source (agree w) guardAt s u ∧
  (∃ z, Reachable SSA.source u z ∧ SSA.control z = .halted (.word v)) ∧
  ∃ z, Run s (List.replicate n .tau) z ∧ returned sp dst z

theorem complete {w sp dst s u v} (guardAt : System → SSA.State → SSA.State → Prop)
    (last : widths s = []) (ok : finished w sp dst (arch s).isa (SSA.control u) = some v) :
    Witness sp dst w 0 v guardAt s u := by
  unfold finished at ok
  split at ok <;> try contradiction
  next n halt =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, guard, pure] at ok
    obtain ⟨_, h, eq⟩ := ok
    split at h <;> try contradiction
    next good =>
      cases eq
      simp at good
      have val := good.2
      refine ⟨.done ?_ ?_, ⟨u, .refl _, halt⟩, s, .done last, good.1⟩
      · simp [agree, output, last, SSA.result, halt, val]
      · intro l t edge
        change issue s = some (l,t) at edge
        simp [issue, last] at edge

theorem replay_sound {g w fuel sp dst n ns v s u}
    (ok : replay g w fuel sp dst n (arch s).isa (SSA.control u) = some (ns,v))
    (bound : Bound g s.memory) (lens : widths s = ns) :
    Witness sp dst w ns.length v (cut fuel) s u := by
  induction n generalizing ns s u with
  | zero => contradiction
  | succ n ih =>
    simp only [replay] at ok
    split at ok <;> try contradiction
    next f running =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
      obtain ⟨b, hit, op, dec, ok⟩ := ok
      cases op with
      | trap => contradiction
      | user i =>
        simp only [Option.bind_eq_some_iff, pure] at ok
        obtain ⟨_, legal, y, matched, ⟨tail,r⟩, rest, eq⟩ := ok
        cases eq
        have rip : b.pc = (arch s).isa.rip.toNat := by simpa using List.find?_some hit
        have fetched := bound b (List.mem_of_find?_eq_some hit)
        rw [rip] at fetched
        simp [guard] at legal
        obtain ⟨live, _, frame⟩ := legal
        obtain ⟨a, ctrl, path⟩ := sync_sound matched u rfl
        let t := put s (retire (arch s) (X86.step i (arch s).isa)) tail
        have edge : issue s = some (.tau, t) :=
          issue_of_fetch lens live fetched dec (.inl (by simp))
        have cpu : (arch t).isa = X86.step i (arch s).isa := by simp [t, arch, put, retire]
        have len : widths t = tail := by simp [t, widths, put]
        have after : Witness sp dst w tail.length r (cut fuel) t a := by
          split at rest
          · simp only [Option.map_eq_some_iff] at rest
            obtain ⟨_, fin, eq⟩ := rest
            cases eq
            exact complete (sp := sp) (dst := dst) _ len (by rw [ctrl, cpu]; exact fin)
          · exact ih (s := t) (u := a) (by rw [cpu, ctrl]; exact rest) bound len
        obtain ⟨rel, ⟨z, ⟨_, run⟩, halt⟩, endState, steps, ret⟩ := after
        obtain ⟨_, pre⟩ := path.2
        refine ⟨.move ?_ ⟨_, _, i, lens, by rw [fetched]; exact dec, ctrl.symm ▸ matched⟩
          edge (unique edge) path rel, ⟨z, ⟨_, pre.trans run⟩, halt⟩, endState, ?_, ret⟩
        · simp [agree, output, lens, SSA.result, running]
        · rw [List.length_cons, List.replicate_succ]
          refine .next edge ⟨rfl, ?_⟩ steps
          rw [cpu]
          exact congrArg X86.Mem.mk frame

/-- The result property is quantified over every reachable state. In
addition to simulation we exhibit termination and bound every finite prefix. -/
def Transferred (w n v : Nat) (guardAt : System → SSA.State → SSA.State → Prop)
    (s : System) (u : SSA.State) : Prop :=
  (cutpoints machine SSA.source (agree w) guardAt).rel s u ∧
  ContractSatisfied (silent SSA.source) u (SSA.summary.contract v u) ∧
  ContractSatisfied machine s {
    pre := fun _ => True
    post := fun t => same s t ∧ (widths t = [] → maskU w ((arch t).isa.regs.get .rax).toNat = v)
    rely := fun _ _ => True
    guarantee := same
    traceSafe := fun tr => tr.length ≤ n ∧ ∀ l ∈ tr, l = .tau } ∧
  ∃ z, Steps machine s (List.replicate n .tau) z ∧ widths z = [] ∧
    returned ((arch s).isa.regs.get .rsp) (target (arch s)) z

/-- Transfer any observable SSA contract that tolerates internal stutters. -/
theorem transfer_observed {src : MachineSemantics (Effect.platform port)} {w guardAt s u pre post guarantee safe}
    (start : (cutpoints machine src (agree w) guardAt).rel s u)
    (stutter : ∀ x, guarantee x x)
    (impl : ContractSatisfied (silent src) u
      (observed SSA.result pre post guarantee safe)) :
    ContractSatisfied machine s
      (observed (output w) pre post guarantee fun tr => safe (mapTrace some tr)) :=
  satisfied_observed (cutpoints machine src (agree w) guardAt) start
    (observe := output w) (view := SSA.result) (fun _ _ r => Alignment.agrees r) stutter impl

theorem transfer_return_contract {w guardAt s u pre post guarantee safe}
    (start : (cutpoints machine SSA.source (agree w) guardAt).rel s u)
    (stutter : ∀ x, guarantee x x)
    (impl : ContractSatisfied (silent SSA.source) u
      (observed SSA.result pre post guarantee safe)) :
    ContractSatisfied machine s
      (observed (output w) pre post guarantee fun tr => safe (mapTrace some tr)) :=
  transfer_observed (src := SSA.source) (w := w) (guardAt := guardAt) start stutter impl

theorem transfer {w n v guardAt s u}
    (h : Witness ((arch s).isa.regs.get .rsp) (target (arch s)) w n v guardAt s u) :
    Transferred w n v guardAt s u := by
  obtain ⟨start, src, z, run, ret⟩ := h
  have impl := SSA.valid v u trivial src
  have sat := transfer_return_contract (w := w) (guardAt := guardAt) start
    (pre := fun _ => True) (post := fun x => ∀ y, x = some y → y = v)
    (guarantee := fun _ _ => True) (safe := fun _ => True) (fun _ => trivial) impl
  refine ⟨start, impl, ⟨trivial, ?_, ?_, ?_⟩, z, run.steps, run.terminal, ret⟩
  · rintro t l b ⟨_, path⟩ edge
    obtain ⟨_, _, tail⟩ := (run.prefix_run path).2
    exact (tail.prefix_run (Steps.single edge)).1
  · rintro t ⟨ts, path⟩
    exact ⟨(run.prefix_run path).1, fun last =>
      sat.reachPost t ⟨ts, path⟩ _ (by simp [output, last])⟩
  · intro tr t path
    obtain ⟨_, rest, eq, _⟩ := run.prefix_run path
    have len := congrArg List.length eq
    simp at len
    refine ⟨by omega, fun l mem => ?_⟩
    have m : l ∈ List.replicate n Label.tau := eq.symm ▸ List.mem_append_left rest mem
    exact (List.mem_replicate.mp m).2

open Solver.Binary.Artifact

/-- Check the symbol name, address, size and executable file slice in
the very same parsed file. No disassembler or proposed address is trusted. -/
def Installed (file : File) (f : Fn) (pc : Nat) (xs : Chunks) : Prop :=
  (∃ tab slot, file.symbol tab slot pc xs.flatten.length true
    (some f.name.toUTF8.data.toList) = true) ∧
  ∃ img, parse file.bytes false = some img ∧ ∀ before,
    fetch (load img before) pc xs.flatten.length = xs.flatten

theorem install {file : File} {f pc xs img r tab slot}
    (parsed : parse file.bytes false = some img) (valid : Mapping.ok r file)
    (mem : r.segment file ∈ img.segments)
    (symbol : file.symbol tab slot pc (List.flatten xs).length true
      (some (Fn.name f).toUTF8.data.toList) = true)
    (extent : r.base ≤ pc ∧ pc + xs.flatten.length ≤ r.base + r.len)
    (raw : file.slice (r.off + (pc-r.base)) xs.flatten.length = xs.flatten) :
    Installed file f pc xs := by
  refine ⟨⟨_, _, symbol⟩, img, parsed, fun before => ?_⟩
  rw [fetch_slice valid mem (load_loaded (parse_check parsed) before) extent.1 extent.2, raw]

def arguments (f : Fn) (a : X86.Cpu) : List Word :=
  f.params.zipIdx.map fun ((_, ty), i) => maskU ty.bits (argument a i)

def initial (mem : PhysicalMemory) (a : X86.Cpu) (ns : List Nat) : System :=
  ⟨fun _ => ⟨⟨a, .user, fun _ => 0, fun _ => 0, 0, false, []⟩, ns, fun _ => none, ()⟩,
    mem, (), fun _ => (), (), (), ()⟩

def checkInput (f : Fn) (pc : Nat) (xs : Chunks) (fuel : Nat) (a : X86.Cpu) :
    Option (List Nat × Nat) := do
  let .i w := f.ret | none
  guard (f.params.all fun (_, ty) => match ty with
    | .i bits => 0 < bits && bits ≤ 64
    | .ptr => true
    | _ => false)
  guard (0 < w && w ≤ 64 && a.rip.toNat == pc)
  let x ← Effect.enter f (arguments f a) { mem := Mem.empty }
  let sp := a.regs.get .rsp
  replay (Solver.Binary.layout pc xs) w fuel sp (a.readMem .q sp) fuel a x

def ClosedForProperty (file : File) (f : Fn) (pc : Nat) (xs : Chunks) (fuel : Nat)
    (a : X86.Cpu) (ns : List Nat) (v : Nat) : Prop :=
  Installed file f pc xs ∧ a.rip.toNat = pc ∧
  ∃ img, parse file.bytes false = some img ∧
  LinkedStack.AtEntry f (arguments f a) { mem := Mem.empty } fun x =>
    ∀ before u, Transferred f.ret.bits ns.length v (cut fuel)
      (initial (load img before) a ns) (SSA.set u x)

theorem closed {file f pc xs fuel a ns v} (link : Installed file f pc xs)
    (ok : checkInput f pc xs fuel a = some (ns,v)) :
    ClosedForProperty file f pc xs fuel a ns v := by
  unfold checkInput at ok
  split at ok <;> try contradiction
  next w ty =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
    obtain ⟨_, _, _, valid, x, start, run⟩ := ok
    simp [guard] at valid
    obtain ⟨img, parsed, raw⟩ := link.2
    refine ⟨link, valid.2.2, img, parsed, x, start, fun before u => transfer ?_⟩
    rw [ty]
    apply replay_sound (g := Solver.Binary.layout pc xs) (sp := a.regs.get .rsp)
      (dst := a.readMem .q (a.regs.get .rsp)) (n := fuel) _ (Solver.Binary.Control.bound_chunks (raw before)) rfl
    simpa [SSA.control, SSA.set, Effect.setControl, initial, arch, widths, Ty.bits] using run

private theorem align_steps {source : MachineSemantics (Effect.platform port)} {w s z u t n}
    (steps : Steps machine s (List.replicate (n+1) .tau) z) (last : widths z = [])
    (empty : SSA.result u = none) (final : agree w z t) (path : (silent source).step u .tau t) :
    Alignment machine source (agree w) (fun _ _ _ => True) s u := by
  induction n generalizing s with
  | zero =>
    cases steps with
    | step edge rest =>
      cases rest
      refine .move ?_ trivial edge (unique edge) path (.done final ?_)
      · change issue _ = some _ at edge
        cases h : widths s <;> simp [issue, h, agree, output, empty] at edge ⊢
      · intro l b step
        change issue z = some (l,b) at step
        simp [issue, last] at step
  | succ n ih =>
    rw [List.replicate_succ] at steps
    cases steps with
    | step edge rest =>
      refine .move ?_ trivial edge (unique edge) ⟨rfl, 0, .refl _⟩ (ih rest)
      change issue _ = some _ at edge
      cases h : widths s <;> simp [issue, h, agree, output, empty] at edge ⊢

/-- Straight-line constant returns need no concrete data-state sample.
Keep the SSA entry until the final instruction, then match its RET. -/
theorem align_return {src : MachineSemantics (Effect.platform port)} {w s z u t n}
    (run : Run s (List.replicate (n+1) .tau) z)
    (before : SSA.result u = none) (after : agree w z t)
    (path : (silent src).step u .tau t) :
    Alignment machine src (agree w) (fun _ _ _ => True) s u :=
  align_steps run.steps run.terminal before after path

def Constant (file : File) (f : Fn) (pc : Nat) (xs : Chunks) (v : Nat) : Prop :=
  Installed file f pc xs ∧
  ∃ img, parse file.bytes false = some img ∧
  ∀ (a : X86.Cpu), a.stopped = false → a.rip.toNat = pc →
    X86.canonical (a.readMem .q (a.regs.get .rsp)) = true →
    ∀ rt, LinkedStack.AtEntry f (arguments f a) rt fun x => ∀ before u,
      Transferred f.ret.bits xs.length (maskU f.ret.bits v) (fun _ _ _ => True)
        (initial (load img before) a (xs.map List.length)) (SSA.set u x)

theorem constant {file f pc xs v} (link : Installed file f pc xs)
    (ok : returns f v = true ∧ check pc none xs = some (.ret v)) : Constant file f pc xs v := by
  obtain ⟨ret, code⟩ := ok
  obtain ⟨img, parsed, raw⟩ := link.2
  refine ⟨link, img, parsed, fun a live rip canon rt => ?_⟩
  have start : ∃ x, Effect.enter f (arguments f a) rt = some x ∧
      (∀ u, SSA.result (SSA.set u x) = none) ∧
      SSA.advance .ret 1 x = some (.halted (.word (maskU f.ret.bits v))) := by
    unfold returns at ret
    split at ret <;> try contradiction
    next _ val w blocks ty =>
      have eq := eq_of_beq (Bool.and_eq_true_iff.mp ret).2
      simp [Effect.enter, blocks, SSA.result, SSA.control, SSA.set, Effect.setControl,
        SSA.advance, SSA.boundary, Effect.next, Effect.localTerm, finish, evalScalar, ty, Ty.bits, eq]
  obtain ⟨x, entered, empty, go⟩ := start
  refine ⟨x, entered, fun before u => transfer ?_⟩
  let s := initial (load img before) a (xs.map List.length)
  obtain ⟨z, run, post⟩ := execute (s := s) code (covers_fetch (raw before)) rfl live canon rip
    (by simp [known])
  obtain ⟨t, halt, path⟩ := SSA.advance_sound go (SSA.set u x)
    (by simp [SSA.control, SSA.set, Effect.setControl])
  have len : xs.length ≠ 0 := by
    intro h
    simp [List.length_eq_zero_iff.mp h, LinkedValue.check] at code
  have tr : trace xs (.ret v) = List.replicate xs.length .tau := by
    unfold trace
    conv => rhs; rw [← Nat.sub_add_cancel (show 1 ≤ xs.length by omega)]
    rw [List.replicate_succ']
    rfl
  rw [tr] at run
  refine ⟨?_, ⟨t, ⟨_, path.2.choose_spec⟩, halt⟩, z, run, post.1, post.2.1⟩
  have final : agree f.ret.bits z t := by
    simp [agree, output, run.terminal, SSA.result, halt, post.2.2]
  rw [← Nat.sub_add_cancel (show 1 ≤ xs.length by omega)] at run
  exact align_return run (empty u) final path

namespace Symbolic

/-- Split open guards before taking either continuation. This keeps the
successor PC and block label concrete even for an unknown register file. -/
def fork (b : Bool) (yes no : Prop) : Prop :=
  (b = true → yes) ∧ (b = false → no)

def jump (f : Effect.Frame) (label : String) : Control :=
  match f.fn.blocks.find? (fun b => b.label == label) with
  | some b => .running ⟨f.fn, b, f.rt.arrive f.block.label⟩
  | none => .faulted "missing target"

/-- Put large constants on the left of addition and multiplication. Reduction
of Nat.add otherwise recurses on a potentially full-width immediate. -/
def localStep (f : Effect.Frame) : Effect.Outcome :=
  match f.block.body with
  | ⟨dst, .binop .add ⟨false, false, _, _⟩ w lhs (.int _ c)⟩ :: rest =>
    let m := if w == 0 then 32 else w
    match evalScalar f.rt m lhs with
    | some (.word x) =>
      let y := mask m c
      let value := maskU m ((BitVec.ofNat m y).toNat + (BitVec.ofNat m x).toNat)
      .tau (Effect.resume f rest (f.rt.bindResult dst (.word value)))
    | _ => Effect.next SSA.resolve f
  | ⟨dst, .binop .mul ⟨false, false, _, _⟩ w lhs (.int _ c)⟩ :: rest =>
    let m := if w == 0 then 32 else w
    match evalScalar f.rt m lhs with
    | some (.word x) =>
      let y := mask m c
      let value := maskU m ((BitVec.ofNat m y).toNat * (BitVec.ofNat m x).toNat)
      .tau (Effect.resume f rest (f.rt.bindResult dst (.word value)))
    | _ => Effect.next SSA.resolve f
  | ⟨dst, .binop .sub ⟨false, false, _, _⟩ w lhs rhs⟩ :: rest =>
    let m := if w == 0 then 32 else w
    match evalScalar f.rt m lhs, evalScalar f.rt m rhs with
    | some (.word x), some (.word y) =>
      let value := maskU m (2^m + (BitVec.ofNat m x).toNat - (BitVec.ofNat m y).toNat)
      .tau (Effect.resume f rest (f.rt.bindResult dst (.word value)))
    | _, _ => Effect.next SSA.resolve f
  | _ => Effect.next SSA.resolve f

private theorem localStep_eq (f : Effect.Frame) : localStep f = Effect.next SSA.resolve f := by
  unfold localStep
  split
  · next dst _ _ w lhs bits c rest body =>
    dsimp only
    split
    · next x val =>
      simp only [Effect.next, body, Effect.internal, applyInstr, val]
      simp [evalScalar, evalBinary, deferred, evalBinop, Nat.add_comm]
    · rfl
  · next dst _ _ w lhs bits c rest body =>
    dsimp only
    split
    · next x val =>
      simp only [Effect.next, body, Effect.internal, applyInstr, val]
      simp [evalScalar, evalBinary, deferred, evalBinop, Nat.mul_comm]
    · rfl
  · next dst _ _ w lhs rhs rest body =>
    dsimp only
    split
    · next x y hx hy =>
      simp only [Effect.next, body, Effect.internal, applyInstr, hx, hy]
      simp [evalBinary, deferred, evalBinop, Nat.add_comm]
    · rfl
  · rfl

/-- Split deferred overflow before it can block reduction of a later
selector. A poison arm still has to reach a defined return. -/
def guarded (f : Effect.Frame) : Option (Bool × Control × Control) :=
  match f.block.body with
  | ⟨dst, .binop op ⟨false, true, false, false⟩ w lhs rhs⟩ :: rest =>
    let m := if w == 0 then 32 else w
    match evalScalar f.rt m lhs, evalScalar f.rt m rhs with
    | some (.word x), some (.word y) =>
      let a := (BitVec.ofNat m x).toNat
      let b := (BitVec.ofNat m y).toNat
      let go := fun v => Effect.resume f rest (f.rt.bindResult dst v)
      let check := fun n => some (decide (n < 2^m), go (.word (maskU m n)), go .poison)
      match op with
      | .mul => check (a * b)
      | .shl => if b < m then check (2^b * a) else none
      | _ => none
    | _, _ => none
  | ⟨dst, .binop op ⟨true, unsigned, false, false⟩ w lhs rhs⟩ :: rest =>
    let m := if w == 0 then 32 else w
    match evalScalar f.rt m lhs, evalScalar f.rt m rhs with
    | some (.word x), some (.word y) =>
      let a := (BitVec.ofNat m x).toNat
      let b := (BitVec.ofNat m y).toNat
      let go := fun v => Effect.resume f rest (f.rt.bindResult dst v)
      let check := fun (n : Nat) (z : Int) =>
        let fits := (!unsigned || decide (n < 2^m)) &&
          decide (-(2^(m-1)) ≤ z) && decide (z ≤ 2^(m-1)-1)
        some (fits, go (.word (maskU m n)), go .poison)
      match op with
      | .add => check (a+b) (signedOf m a + signedOf m b)
      | .mul => check (a*b) (signedOf m a * signedOf m b)
      | .shl => if b < m then check (a * 2^b) (signedOf m a * 2^b) else none
      | _ => none
    | _, _ => none
  | ⟨dst, .zext fw tw v true⟩ :: rest =>
    match evalScalar f.rt fw v with
    | some (.word x) =>
      let a := maskU fw x
      let go := fun v => Effect.resume f rest (f.rt.bindResult dst v)
      some (decide (a < 2^(fw-1)), go (.word (maskU tw a)), go .poison)
    | _ => none
  | ⟨dst, .binop .or ⟨false, false, false, true⟩ w lhs rhs⟩ :: rest =>
    let m := if w == 0 then 32 else w
    match evalScalar f.rt m lhs, evalScalar f.rt m rhs with
    | some (.word x), some (.word y) =>
      let a := BitVec.ofNat m x
      let b := BitVec.ofNat m y
      let go := fun v => Effect.resume f rest (f.rt.bindResult dst v)
      some (a.toNat &&& b.toNat == 0, go (.word (a ||| b).toNat), go .poison)
    | _, _ => none
  | ⟨dst, .trunc fw tw v ⟨false, true, false, false⟩⟩ :: rest =>
    match evalScalar f.rt fw v with
    | some (.word x) =>
      let a := maskU fw x
      let b := maskU tw a
      let go := fun v => Effect.resume f rest (f.rt.bindResult dst v)
      some (a == b, go (.word b), go .poison)
    | _ => none
  | ⟨dst, .binop op ⟨false, false, false, false⟩ w lhs (.reg n)⟩ :: rest =>
    let m := if w == 0 then 32 else w
    match evalScalar f.rt m lhs, evalScalar f.rt m (.reg n) with
    | some (.word x), some (.word y) =>
      let a := (BitVec.ofNat m x).toNat
      let b := (BitVec.ofNat m y).toNat
      let go := fun v => Effect.resume f rest (f.rt.bindResult dst v)
      let shift := fun v => some (decide (b < m), go (.word v), go .poison)
      match op with
      | .shl => shift (maskU m (a * 2^b))
      | .lshr => shift (a / 2^b)
      | _ => none
    | _, _ => none
  | ⟨dst, .select cond ty t e⟩ :: rest =>
    match evalScalar f.rt 1 cond, evalScalar f.rt ty.bits t, evalScalar f.rt ty.bits e with
    | some (.word c), some a, some b =>
      match a, b with
      | .word _, .word _ => none
      | _, _ => some (c != 0, Effect.resume f rest (f.rt.bindResult dst a),
                     Effect.resume f rest (f.rt.bindResult dst b))
    | _, _, _ => none
  | _ => none

theorem guarded_sound {f : Effect.Frame} {c t e} (ok : guarded f = some (c,t,e)) (r : Effect.Resolve := SSA.resolve) :
    Effect.next r f = .tau (if c then t else e) := by
  unfold guarded at ok
  split at ok <;> try contradiction
  · next dst op w lhs rhs rest body =>
    dsimp only at ok
    split at ok <;> try contradiction
    next x y hx hy =>
      generalize hm : (if w == 0 then 32 else w) = m at ok hx hy
      split at ok <;> try contradiction
      · cases ok
        simp only [Effect.next, body, Effect.internal, applyInstr, hm, hx, hy]
        simp [evalBinary, deferred, evalBinop]
        split <;> rename_i h <;> simp [← Nat.not_le, h]
      · split at ok <;> try contradiction
        rename_i small
        simp only [BitVec.toNat_ofNat] at small
        cases ok
        simp only [Effect.next, body, Effect.internal, applyInstr, hm, hx, hy]
        simp [evalBinary, deferred, evalBinop, Nat.not_le.mpr small, Nat.mul_comm]
        split <;> rename_i h <;> simp [← Nat.not_le, h]
  · next dst op unsigned w lhs rhs rest body =>
    dsimp only at ok
    split at ok <;> try contradiction
    next x y hx hy =>
      generalize hm : (if w == 0 then 32 else w) = m at ok hx hy
      split at ok <;> try contradiction
      case h_3 =>
        split at ok <;> try contradiction
        rename_i small
        simp only [BitVec.toNat_ofNat] at small
        cases ok
        simp only [Effect.next, body, Effect.internal, applyInstr, hm, hx, hy]
        simp [evalBinary, deferred, evalBinop, Nat.not_le.mpr small]
        repeat' split
        all_goals first | rfl | grind
      all_goals
        cases ok
        simp only [Effect.next, body, Effect.internal, applyInstr, hm, hx, hy]
        simp [evalBinary, deferred, evalBinop]
        repeat' split
        all_goals first | rfl | grind
  · next dst fw tw v rest body =>
    split at ok <;> try contradiction
    next x hx =>
      cases ok
      simp only [Effect.next, body, Effect.internal, applyInstr, hx]
      simp [evalZext]
      split <;> rfl
  · next dst w lhs rhs rest body =>
    dsimp only at ok
    split at ok <;> try contradiction
    next x y hx hy =>
      cases ok
      simp only [Effect.next, body, Effect.internal, applyInstr, hx, hy]
      simp [evalBinary, deferred, evalBinop]
      split <;> split <;> first | rfl | contradiction
  · next dst fw tw v rest body =>
    split at ok <;> try contradiction
    next x hx =>
      cases ok
      simp only [Effect.next, body, Effect.internal, applyInstr, hx]
      simp [evalTrunc]
      split <;> rfl
  · next dst op w lhs n rest body =>
    dsimp only at ok
    split at ok <;> try contradiction
    next x y hx hy =>
      generalize hm : (if w == 0 then 32 else w) = m at ok hx hy
      split at ok <;> try contradiction
      all_goals
        cases ok
        simp only [Effect.next, body, Effect.internal, applyInstr, hm, hx, hy]
        simp [evalBinary, deferred, evalBinop, ← Nat.not_lt]
        split <;> rfl
  · next dst cond ty lhs rhs rest body =>
    split at ok <;> try contradiction
    next v a b hv ha hb =>
      cases a <;> cases b <;> try contradiction
      all_goals
        cases ok
        simp only [Effect.next, body, Effect.internal, applyInstr, hv, ha, hb]
        by_cases h : v = 0 <;> simp [h]

def source (k : Nat → Prop) : Nat → Control → Prop
  | fuel+1, .running f =>
    match f.block.body, f.block.term with
    | [], .cbr c t e =>
      match evalVal f.rt 1 c with
      | some v => fork (v != 0) (source k fuel (jump f t)) (source k fuel (jump f e))
      | none => False
    | _, _ =>
      match guarded f with
      | some (c, t, e) => fork c (source k fuel t) (source k fuel e)
      | none =>
        match localStep f with
        | .tau y => source k fuel y
        | .ret (.word v) => k v
        | _ => False
  | _, _ => False

private theorem source_sound {k fuel x} (ok : source k fuel x)
    (u : SSA.State) (ctrl : SSA.control u = x) :
    ∃ v t, k v ∧ SSA.control t = .halted (.word v) ∧ (silent SSA.source).step u .tau t := by
  induction fuel generalizing x u with
  | zero => contradiction
  | succ fuel ih =>
    cases x with
    | halted | faulted => contradiction
    | running f =>
      have follow (y) (edge : Effect.next SSA.resolve f = .tau y) (rest : source k fuel y) :
          ∃ v t, k v ∧ SSA.control t = .halted (.word v) ∧ (silent SSA.source).step u .tau t := by
        obtain ⟨v, t, good, halt, _, n, path⟩ := ih rest (SSA.set u y)
          (by simp [SSA.control, SSA.set, Effect.setControl])
        exact ⟨v, t, good, halt, rfl, n+1, by
          rw [List.replicate_succ]
          exact .step (.tau u f y ctrl edge) path⟩
      simp only [source] at ok
      split at ok
      · next c t e body term =>
        split at ok
        · next v val =>
          have go (label) (eq : (if v != 0 then t else e) = label) (rest : source k fuel (jump f label)) :
              Effect.next SSA.resolve f = .tau (jump f label) := by
            simp at eq
            simp [Effect.next, body, term, Effect.localTerm, finish, val, eq, jump]
            unfold jump at rest
            split at rest <;> rename_i hit <;> rw [hit] <;> first | rfl | (cases fuel <;> contradiction)
          cases h : v != 0
          · exact follow _ (go e (by simp [h]) (ok.2 h)) (ok.2 h)
          · exact follow _ (go t (by simp [h]) (ok.1 h)) (ok.1 h)
        · contradiction
      · split at ok
        · next c t e hit =>
          have step := guarded_sound hit
          cases h : c
          · exact follow _ (by simpa [h] using step) (ok.2 h)
          · exact follow _ (by simpa [h] using step) (ok.1 h)
        · rw [localStep_eq] at ok
          split at ok
          · next y edge => exact follow y edge ok
          · next v edge =>
            exact ⟨v, _, ok, by simp [SSA.control, Effect.setControl], rfl, 1,
              Steps.single (.ret u f (.word v) ctrl edge)⟩
          · contradiction

/-- The low half of a signed product is independent of signedness. -/
theorem lowProduct (x y : X86.Val) : (X86.Value.imulPair .q x y).1 = x * y := by
  have signed (v : X86.Val) : X86.Value.sval .q v = v.toInt := by
    simp only [X86.Value.sval, X86.Value.uval, X86.Value.trunc_q, BitVec.toInt_eq_msb_cond]
    rfl
  have low (p : Int) :
      BitVec.ofNat 64 ((p % 2^128).toNat % 2^64) = BitVec.ofInt 64 p := by
    rw [BitVec.toNat_eq, BitVec.toNat_ofNat, Nat.mod_mod, BitVec.toNat_ofInt]
    have h := Int.toNat_emod (Int.emod_nonneg p (by decide : (2:Int)^128 ≠ 0))
      (by decide : (0:Int) ≤ 2^64)
    rw [Int.emod_emod_of_dvd _ (by decide : (2:Int)^64 ∣ 2^128)] at h
    exact h.symm
  simp only [X86.Value.imulPair, signed]
  exact (low _).trans (by rw [BitVec.ofInt_mul, BitVec.ofInt_toInt, BitVec.ofInt_toInt])

def machineStep (i : X86.Instr) (a : X86.Cpu) : X86.Cpu :=
  match i.op with
  | .bin .add z (.reg r h) (.imm k) =>
    let x := a.getReg z r h
    let y := X86.Value.trunc z k
    let t := a.setFlags (X86.Flags.add z x y a.flags)
    (t.setReg z r (X86.Value.trunc z (y + x)) h).setRip (a.rip + BitVec.ofNat 64 i.len)
  | .bin .sub .q (.reg r false) (.reg q false) =>
    { X86.step i a with regs := a.regs.set r (a.regs.get r + -(a.regs.get q)) }
  | .imulr .q dst (.reg r false) (some k) =>
    { X86.step i a with regs := a.regs.set dst (k * a.regs.get r) }
  | .shift .shl .q (.reg r false) (.imm8 c) =>
    let n := X86.Flags.shiftCount .q c
    { X86.step i a with regs := a.regs.set r (BitVec.twoPow 64 n * a.regs.get r) }
  | .shift k .d (.reg r false) .cl =>
    let n := (a.getReg .b .rcx).toNat % 32
    let x := a.getReg .d r
    let value := match k with
      | .shl => X86.Value.trunc .d (x <<< n)
      | .shr => X86.Value.trunc .d x >>> n
      | .sar => X86.Value.sar .d x n
    let c := X86.step i a
    { (a.setReg .d r value).setRip (a.rip + BitVec.ofNat 64 i.len) with
      flags := c.flags, oracle := c.oracle }
  | .lea z r ea =>
    if ea.lock then X86.step i a else
    let nr := a.rip + BitVec.ofNat 64 i.len
    let base := ea.base.map (a.regs.get ·) |>.getD 0
    let index := ea.index.map (a.regs.get · * ea.scale.toVal) |>.getD 0
    let addr := if ea.ripRel then nr + ea.disp else ea.disp + (base + index)
    (a.setReg z r addr).setRip nr
  | _ => X86.step i a

private theorem machineStep_eq (i : X86.Instr) (a : X86.Cpu) (live : a.stopped = false) :
    machineStep i a = X86.step i a := by
  unfold machineStep
  split
  · next z r h k op =>
    rcases i with ⟨o, n⟩
    change o = _ at op
    subst o
    simp [X86.step, live, X86.wellFormed2, X86.Operand.isMem, X86.Cpu.readOperand, X86.Cpu.writeOperand,
      X86.Flags.addResult, BitVec.add_comm]
  · next r q op =>
    rcases i with ⟨o, n⟩
    change o = _ at op
    subst o
    simp [X86.step, live, X86.wellFormed2, X86.Operand.isMem, X86.Cpu.readOperand, X86.Cpu.writeOperand,
      X86.Flags.subResult, X86.Cpu.setReg, X86.Cpu.getReg, X86.Cpu.setFlags, X86.Cpu.setRip,
      BitVec.sub_eq_add_neg]
  · next dst r k op =>
    rcases i with ⟨o, n⟩
    change o = _ at op
    subst o
    simp [X86.step, live, show X86.imulrEncodable .q = true from rfl, X86.Cpu.readOperand, X86.Cpu.getReg,
      X86.Cpu.undefBit, X86.Cpu.setFlags, X86.Cpu.setReg, X86.Cpu.setRip, lowProduct, BitVec.mul_comm]
  · next r c op =>
    rcases i with ⟨o, n⟩
    change o = _ at op
    subst o
    by_cases zero : X86.Flags.shiftCount .q c = 0 <;>
      simp [X86.step, live, zero, BitVec.twoPow_mul_eq_shiftLeft, X86.Cpu.readOperand,
        X86.Cpu.writeOperand, X86.Cpu.setReg, X86.Cpu.setRip, X86.Cpu.getReg, X86.Cpu.setFlags,
        X86.Cpu.undefBit]
  · next k r op =>
    rcases i with ⟨o, n⟩
    change o = _ at op
    subst o
    simp only [X86.step, live, X86.Flags.shiftCount, BitVec.toNat_setWidth,
      Nat.mod_mod_of_dvd _ (show 32 ∣ 2^8 by decide), X86.Cpu.readOperand, X86.Cpu.writeOperand]
    by_cases zero : (a.getReg .b .rcx).toNat % 32 = 0 <;>
      simp [zero, X86.Cpu.setReg, X86.Cpu.setRip, X86.Cpu.setFlags, X86.Cpu.undefBit] <;> cases k <;> rfl
  · next z r ea op =>
    rcases i with ⟨o, n⟩
    change o = _ at op
    subst o
    split
    · rfl
    next unlocked =>
      cases eb : ea.base <;> cases ei : ea.index <;>
        simp [X86.step, live, unlocked, X86.Ea.offset, eb, ei, BitVec.add_comm]
  · rfl

/-- Evaluate the shared instruction semantics over an open CPU. Only RET
consumes the return address. All other edges must preserve the data memory. -/
def binary (g : Solver.Binary.Graph) (w v : Nat) (sp : X86.Val) : Nat → X86.Cpu → Prop
  | 0, _ => False
  | fuel+1, a =>
    match g.find? (fun b => b.1 == a.rip.toNat) with
    | none => False
    | some b =>
      match b.2 with
      | .user i =>
        match i.op with
        | .ret => a.regs.get .rsp = sp ∧ maskU w (a.regs.get .rax).toNat = v
        | .jcc cc d =>
          let nr := a.rip + BitVec.ofNat 64 i.len
          fork (cc.eval a.flags)
            (X86.canonical (nr + d) = true ∧ binary g w v sp fuel (a.setRip (nr + d)))
            (binary g w v sp fuel (a.setRip nr))
        | .jmp (.rel d) =>
          let dst := a.rip + BitVec.ofNat 64 i.len + d
          X86.canonical dst = true ∧ binary g w v sp fuel (a.setRip dst)
        | _ =>
          let c := machineStep i a
          let pc := BitVec.ofNat 64 b.1 + BitVec.ofNat 64 i.len
          c.stopped = false ∧ c.mem = a.mem ∧ c.rip = pc ∧
            binary g w v sp fuel { c with rip := pc, ms := none, mem := a.mem }
      | _ => False

private def Executes (w v fuel : Nat) (sp : X86.Val) (a : X86.Cpu) (mem : PhysicalMemory) : Prop :=
  ∃ ns : List Nat, 0 < ns.length ∧ ns.length ≤ fuel ∧
    ∀ s : System, s.memory = mem → (arch s).isa = a → widths s = ns →
      ∃ z, Run s (List.replicate ns.length .tau) z ∧
        returned sp (a.readMem .q sp) z ∧ output w z = some v

private theorem binary_sound {g code w v fuel sp mem} {a : X86.Cpu}
    (lift : Solver.Binary.lift code = some g) (bound : Bound code mem)
    (live : a.stopped = false) (canon : X86.canonical (a.readMem .q sp) = true)
    (ok : binary g w v sp fuel a) :
    Executes w v fuel sp a mem := by
  induction fuel generalizing a with
  | zero => contradiction
  | succ fuel ih =>
    simp only [binary] at ok
    split at ok
    · contradiction
    next b hit =>
      split at ok
      next i op =>
        have rip : b.1 = a.rip.toNat := by simpa using List.find?_some hit
        have member : (b.1, b.2) ∈ g := List.mem_of_find?_eq_some hit
        rw [op, rip] at member
        obtain ⟨block, memBlock, rip, dec⟩ := (Solver.Binary.lift_exact lift _ _).mp member
        have fetched := bound block memBlock
        rw [rip] at fetched
        have edge (s : System) (ns : List Nat) (mem' : s.memory = mem)
            (cpu : (arch s).isa = a) (lens : widths s = block.bytes.length :: ns) :
            issue s = some (.tau, put s (retire (arch s) (X86.step i a)) ns) := by
          subst a
          exact issue_of_fetch lens live (mem' ▸ fetched) dec (.inl (by simp))
        have follow (c : X86.Cpu) (eq : X86.step i a = c) (running : c.stopped = false)
            (frame : c.mem = a.mem) (rest : binary g w v sp fuel c) :
            Executes w v (fuel+1) sp a mem := by
          obtain ⟨ns, _, len, tail⟩ := ih running (by simpa only [X86.Cpu.readMem, frame] using canon) rest
          refine ⟨block.bytes.length :: ns, Nat.succ_pos _, Nat.succ_le_succ len, ?_⟩
          intro s memory cpu lens
          have step := edge s ns memory cpu lens
          rw [eq] at step
          obtain ⟨z, run, ret, val⟩ := tail (put s (retire (arch s) c) ns) memory
            (show (arch (put s (retire (arch s) c) ns)).isa = c by simp [arch, put, retire])
            (by simp [widths, put])
          rw [List.length_cons, List.replicate_succ]
          simp only [X86.Cpu.readMem, frame] at ret
          exact ⟨z, .next step ⟨rfl, by simp [arch, put, retire, frame, ← cpu]⟩ run, ret, val⟩
        split at ok
        · next op =>
          obtain ⟨stack, val⟩ := ok
          have ret : X86.step i a = { a.setReg .q .rsp (sp + 8) with rip := a.readMem .q sp } := by
            rcases i with ⟨o, n⟩
            change o = _ at op
            subst o
            simp [X86.step, live, stack, canon]
          refine ⟨[block.bytes.length], Nat.succ_pos _, Nat.succ_le_succ (Nat.zero_le _), ?_⟩
          intro s memory cpu lens
          have step := edge s [] memory cpu lens
          rw [ret] at step
          refine ⟨_, .next step ⟨rfl, ?_⟩ (.done ?_), ?_, ?_⟩
          · simp [arch, put, retire, X86.Cpu.setReg, ← cpu]
          · simp [widths, put]
          · simp [returned, arch, put, retire, X86.Cpu.setReg, X86.Value.writeView]
          · simp [output, arch, put, retire, widths, X86.Cpu.setReg, val]
        · next cc d op =>
          rcases i with ⟨o, n⟩
          change o = _ at op
          subst o
          cases h : cc.eval a.flags
          · exact follow (a.setRip (a.rip + BitVec.ofNat 64 n)) (by simp [X86.step, live, h]) live rfl (ok.2 h)
          · obtain ⟨can, go⟩ := ok.1 h
            exact follow (a.setRip (a.rip + BitVec.ofNat 64 n + d)) (by simp [X86.step, live, h, X86.Cpu.setRipChecked, can]; rfl) live rfl go
        · next d op =>
          rcases i with ⟨o, n⟩
          change o = _ at op
          subst o
          obtain ⟨can, go⟩ := ok
          exact follow (a.setRip (a.rip + BitVec.ofNat 64 n + d))
            (by simp [X86.step, live, X86.Cpu.setRipChecked, can]; rfl) live rfl go
        · obtain ⟨active, frame, pc, rest⟩ := ok
          have run : (machineStep i a).ms = none := by simpa [X86.Cpu.stopped] using active
          rw [← pc, ← run, ← frame] at rest
          exact follow (machineStep i a) (machineStep_eq i a live).symm active frame rest
      · contradiction

/-- Half-open modular result range. Both bounds are normalized to the
return width by the proposer. The forbidden interval must be unreachable. -/
def inRange (lo hi v : Nat) : Prop :=
  if lo < hi then (v < lo → False) ∧ (hi ≤ v → False)
  else hi ≤ v → v < lo → False

theorem inRange_iff (lo hi v : Nat) :
    inRange lo hi v ↔ if lo < hi then lo ≤ v ∧ v < hi else lo ≤ v ∨ v < hi := by
  unfold inRange
  split <;> constructor <;> grind

theorem nonnull_iff (v : Nat) : inRange 1 0 v ↔ v ≠ 0 := by
  rw [inRange_iff]
  split <;> omega

def bounded (bounds : Option (Nat × Nat)) (v : Nat) (p : Prop) : Prop :=
  match bounds with
  | none => p
  | some (lo, hi) => p ∧ inRange lo hi v

theorem bounded_iff (bounds : Option (Nat × Nat)) (v : Nat) (p : Prop) :
    bounded bounds v p ↔ p ∧ ∀ lo hi, bounds = some (lo, hi) → inRange lo hi v := by
  rcases bounds with _ | ⟨lo, hi⟩ <;> simp [bounded]

/-- A proof obligation over open terms. The parameters are free CPU
projections. The two evaluators share only the calling convention and the
result comparison. Neither side may cross a visible event. -/
def Check (f : Fn) (pc : Nat) (xs : Chunks) (fuel : Nat) (g : Solver.Binary.Graph)
    (bounds : Option (Nat × Nat) := none) : Prop :=
  ∀ (cpu : X86.Cpu) (rt : Rt),
    let a := { cpu with ms := none, rip := BitVec.ofNat 64 pc }
    match Effect.enter f (arguments f a) rt with
    | none => False
    | some x => source (fun v => bounded bounds v (binary g f.ret.bits v
        (a.regs.get .rsp) xs.length a)) fuel x

def Universal (file : File) (f : Fn) (pc : Nat) (xs : Chunks)
    (bounds : Option (Nat × Nat) := none) : Prop :=
  Installed file f pc xs ∧
  ∃ img, parse file.bytes false = some img ∧
  ∀ a : X86.Cpu, a.stopped = false → a.rip.toNat = pc →
    X86.canonical (a.readMem .q (a.regs.get .rsp)) = true →
    ∀ rt, LinkedStack.AtEntry f (arguments f a) rt fun x =>
      ∀ before u, ∃ (ns : List Nat) (v : Nat), ns.length ≤ xs.length ∧
        bounded bounds v (Transferred f.ret.bits ns.length v (fun _ _ _ => True)
          (initial (load img before) a ns) (SSA.set u x))

theorem sound {file f pc xs fuel g bounds} (link : Installed file f pc xs)
    (lift : Solver.Binary.lift (Solver.Binary.layout pc xs) = some g)
    (valid : Check f pc xs fuel g bounds) : Universal file f pc xs bounds := by
  obtain ⟨img, parsed, raw⟩ := link.2
  refine ⟨link, img, parsed, fun a live rip canon rt => ?_⟩
  have ok := valid a rt
  have eq : { a with ms := none, rip := BitVec.ofNat 64 pc } = a := by
    have run : a.ms = none := by simpa [X86.Cpu.stopped] using live
    rw [← rip, BitVec.ofNat_toNat, BitVec.setWidth_eq, ← run]
  dsimp only at ok
  rw [eq] at ok
  split at ok
  · contradiction
  next x enter =>
    refine ⟨x, enter, fun before u => ?_⟩
    obtain ⟨v, t, code, halt, path⟩ := source_sound ok (SSA.set u x)
      (by simp [SSA.control, SSA.set, Effect.setControl])
    obtain ⟨code, range⟩ := (bounded_iff ..).mp code
    obtain ⟨ns, pos, len, exec⟩ := binary_sound lift
      (Solver.Binary.Control.bound_chunks (raw before)) live canon code
    obtain ⟨z, run, ret, out⟩ := exec (initial (load img before) a ns) rfl rfl rfl
    refine ⟨ns, v, len, (bounded_iff ..).mpr ⟨transfer ⟨?_, ⟨t, ⟨_, path.2.choose_spec⟩, halt⟩, z, run, ret⟩, range⟩⟩
    have empty : SSA.result (SSA.set u x) = none := by
      unfold Effect.enter at enter
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure] at enter
      obtain ⟨_, _, hx⟩ := enter
      cases hx
      simp [SSA.result, SSA.control, SSA.set, Effect.setControl]
    rw [← Nat.sub_add_cancel pos] at run
    exact align_return run empty (by simp [agree, out, SSA.result, halt]) path

/-- A matched return with a concrete execution and a transferred scalar
contract. The data frame is stated separately for each memory discipline. -/
def ObservedReturn (src : MachineSemantics (Effect.platform port))
    (w v : Nat) (s : System) (u : SSA.State) : Prop :=
  Alignment machine src (agree w) (fun _ _ _ => True) s u ∧
  ContractSatisfied (silent src) u ((SSA.summaryFor src).contract v u) ∧
  ContractSatisfied machine s (observed (output w) (fun _ => True)
    (fun x => ∀ y, x = some y → y = v) (fun _ _ => True) (fun _ => True))

theorem observed_return {src : MachineSemantics (Effect.platform port)} {w v s u}
    (rel : Alignment machine src (agree w) (fun _ _ _ => True) s u)
    (sat : ContractSatisfied (silent src) u ((SSA.summaryFor src).contract v u)) :
    ObservedReturn src w v s u :=
  ⟨rel, sat, transfer_observed (src := src) (w := w) (guardAt := fun _ _ _ => True)
    (pre := fun _ => True) (post := fun x => ∀ y, x = some y → y = v)
    (guarantee := fun _ _ => True) (safe := fun _ => True) rel (fun _ => trivial) sat⟩

namespace Load

/-- Sequential flat data memory. Only normal reads are internal here.
The handler uses the entry CPU's bytes at the address requested by SSA. -/
def resolve : Effect.Resolve := fun _ p _ => some p.toUInt64

def reply (m : X86.Mem) (p : PhysAddr) (n : Nat) : EffectResponse :=
  .word (UInt64.ofBitVec (m.readN p.toBitVec n))

def handle (m : X86.Mem) : Effect.Handler port := fun s _ req res l t =>
  ∃ p n, req = .load .normal p n .none ∧ res = reply m p n ∧ l = .tau ∧ t = s

def src (m : X86.Mem) := Effect.machine port resolve (handle m) 0

theorem deterministic (m : X86.Mem) (a : SSA.State) (l : Label) (b : SSA.State)
    (k : Label) (c : SSA.State) (x : (src m).step a l b) (y : (src m).step a k c) : b = c := by
  cases x <;> cases y <;> simp_all [handle] <;> grind

structure Object where
  name : String
  addr : Nat
  size : Nat
  table : Nat
  slot : Nat

def linked (file : File) (f : Fn) (obj : Option Object) : Bool :=
  let bound := fun name size => match obj with
    | some o => name == o.name && size ≤ o.size
    | none => false
  let value := fun v => match v with
    | Val.glob name => bound name 0
    | _ => true
  let symbol := match obj with
    | none => true
    | some o => file.symbol o.table o.slot o.addr o.size false (some o.name.toUTF8.data.toList)
  symbol && f.blocks.all fun b =>
    (match b.term with | .ret (some v) => value v | _ => false) &&
    b.body.all fun s =>
      match s.body with
      | .load ty (.glob name) _ => bound name (typeSize ty)
      | .load _ (.reg _) _ => true
      | .binop _ _ _ x y | .icmp _ _ x y | .icmpSameSign _ _ x y => value x && value y
      | .select c _ x y => value c && value x && value y
      | .zext _ _ v _ | .sext _ _ v | .trunc _ _ v _ | .freeze _ v
      | .ptrtoint _ v => value v
      | .gep _ (.reg _) steps => steps.all fun step => value step.value
      | _ => false

def runtime (obj : Option Object) : Rt :=
  { mem := Mem.empty, globalAddr := fun name =>
      match obj with
      | some o => if o.name == name then o.addr else symbolicGlobal name
      | none => symbolicGlobal name }

/-- Resolve the request before branching on a symbolic address. In a
runtime with no private blocks this is exactly the shared load rule. -/
def request (f : Effect.Frame) : Effect.Outcome :=
  match f.block.body with
  | ⟨dst, .load ty ptr _⟩ :: rest =>
    if f.rt.privateBlocks.isEmpty then
      match evalVal f.rt 64 ptr with
      | some p =>
        let n := typeSize ty
        if 0 < n && n ≤ 8 then
          .vis (.load .normal p.toUInt64 n .none) fun
            | .word v => Effect.resume f rest (f.rt.bindResult dst (.word (maskU ty.bits v.toNat)))
            | .poison => Effect.resume f rest (f.rt.bindResult dst .poison)
            | .faulted why => .faulted why
            | .unit => .faulted "missing word"
        else Effect.next resolve f
      | none => Effect.next resolve f
    else Effect.next resolve f
  | ⟨_, .store ty ptr val _⟩ :: rest =>
    if f.rt.privateBlocks.isEmpty then
      match evalVal f.rt 64 ptr, evalScalar f.rt ty.bits val with
      | some p, some (.word x) =>
        let n := typeSize ty
        if 0 < n && n ≤ 8 then
          .vis (.store .normal p.toUInt64 n (maskU ty.bits x).toUInt64 .none) fun
            | .unit => Effect.resume f rest f.rt
            | .faulted why => .faulted why
            | _ => .faulted "expected unit"
        else Effect.next resolve f
      | _, _ => Effect.next resolve f
    else Effect.next resolve f
  | _ => Effect.next resolve f

theorem request_eq (f : Effect.Frame) : request f = Effect.next resolve f := by
  unfold request
  split <;> try rfl
  next dst ty ptr align rest body =>
    split <;> try rfl
    next empty =>
      split <;> try rfl
      next p val =>
        dsimp only
        split <;> try rfl
        next width =>
          have shared : Effect.privatePtr f.rt ptr = false := by
            simp [Effect.privatePtr, val, List.isEmpty_iff.mp empty]
          have external : Effect.internal f.rt (.load ty ptr align) = false := by
            cases ty <;> simp [Effect.internal, shared]
          simp [Effect.next, body, external, Effect.access, shared, val, width, resolve, guard]
          <;> first | rfl | (funext v; cases v <;> rfl)

  next dst ty ptr val align rest body =>
    split <;> try rfl
    next empty =>
      split <;> try rfl
      next p x addr value =>
        dsimp only
        split <;> try rfl
        next width =>
          have shared : Effect.privatePtr f.rt ptr = false := by
            simp [Effect.privatePtr, addr, List.isEmpty_iff.mp empty]
          have external : Effect.internal f.rt (.store ty ptr val align) = false := by
            cases ty <;> simp [Effect.internal, shared]
          simp [Effect.next, body, external, Effect.access, shared, addr, value, width, resolve, guard]
          <;> first | rfl | (funext v; cases v <;> rfl)

/-- The external block packs the entire flat address into the offset.
The tag is discarded by the resolver, never by the SSA evaluator. -/
def external (x : X86.Val) : Word := ptrOf 1 x.toNat

def pointerParam (f : Fn) (n : String) : Bool :=
  f.params.any fun (m, ty) => m == n && (match ty with | .ptr => true | _ => false)

def gepBase (f : Fn) (n : String) : Bool :=
  f.blocks.any fun b => b.body.any fun s =>
    match s.body with | .gep _ (.reg m) _ => m == n | _ => false

/-- Some pointer argument enters the external block. -/
def indexes (f : Fn) : Bool := f.params.any fun (n, _) => pointerParam f n && gepBase f n

def comparesPtr (f : Fn) : Bool :=
  f.blocks.any fun b => b.body.any fun s =>
    match s.body with | .icmp _ .ptr _ _ => true | _ => false

/-- Once a comparison can observe the block tag, all pointer arguments carry it. -/
def inputs (f : Fn) (a : X86.Cpu) : List Word :=
  f.params.zipIdx.map fun ((name, ty), i) =>
    if (match ty with | .ptr => true | _ => false) &&
        (gepBase f name || (indexes f && comparesPtr f)) then
      external (BitVec.ofNat 64 (argument a i))
    else maskU ty.bits (argument a i)

/-- A pointer argument, or a GEP from one: an external word. -/
def taggedPtr (f : Fn) : Val → Bool
  | .reg n => pointerParam f n || f.blocks.any fun b => b.body.any fun s =>
      s.result == some n &&
        (match s.body with | .gep _ (.reg m) _ => pointerParam f m | _ => false)
  | _ => false

/-- A constant or loaded pointer: an untagged flat address. -/
def flatPtr (f : Fn) : Val → Bool
  | .reg n => !pointerParam f n && f.blocks.any fun b => b.body.any fun s =>
      s.result == some n && (match s.body with | .load .ptr _ _ => true | _ => false)
  | .null | .undef | .glob _ => true
  | _ => false

/-- Both operands of every pointer comparison use the same representation.
Without an indexed argument every word is flat. -/
def comparable (f : Fn) : Bool :=
  !indexes f || f.blocks.all fun b => b.body.all fun s =>
    match s.body with
    | .icmp _ .ptr x y =>
      (taggedPtr f x && taggedPtr f y) || (flatPtr f x && flatPtr f y)
    | _ => true

/-- The entry state of the replay. Mixed comparisons have none. -/
def entry (f : Fn) (a : X86.Cpu) (obj : Option Object) : Option Control :=
  if comparable f then Effect.enter f (inputs f a) (runtime obj) else none

theorem entry_sound {f a obj x} (ok : entry f a obj = some x) :
    comparable f = true ∧ Effect.enter f (inputs f a) (runtime obj) = some x := by
  unfold entry at ok
  split at ok
  · exact ⟨by assumption, ok⟩
  · contradiction

/-- The external representation preserves flat-address equality. -/
theorem external_beq (x y : X86.Val) : (external x == external y) = (x == y) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  apply BitVec.eq_of_toNat_eq
  have flat : (1 * 2^64 + x.toNat : Nat) = 1 * 2^64 + y.toNat := h
  omega

theorem external_eq_iff (x y : X86.Val) : external x = external y ↔ x = y := by
  rw [← beq_iff_eq, external_beq, beq_iff_eq]

theorem external_compare (order : IcmpPred → Word → Word → Bool) (x y : X86.Val) :
    comparePtr order .eq (external x) (external y) = (x == y) ∧
    comparePtr order .ne (external x) (external y) = (x != y) := by
  refine ⟨external_beq x y, ?_⟩
  change (!(external x == external y)) = !(x == y)
  rw [external_beq]

theorem external_addr (x : X86.Val) : (external x).toUInt64.toBitVec = x := by
  apply BitVec.eq_of_toNat_eq
  change (2^64 + x.toNat) % 2^64 = _
  have := x.isLt
  omega

theorem external_word (x : X86.Val) : BitVec.ofNat 64 (external x) = x :=
  external_addr x

theorem external_gep (r : Rt) (empty : r.mem = Mem.empty) (x : X86.Val) (k : Int) (ty : Ty) (w : Nat) :
    gepOf r.mem (.i 8) (external x) r [⟨ty, .int w k⟩] =
      some (external (x + BitVec.ofInt 64 k)) := by
  have blk (v : X86.Val) : blockOf (external v) = 1 := by
    unfold blockOf external ptrOf
    have := v.isLt
    omega
  have ofs : ofsOf (external x) = x.toNat := by
    unfold ofsOf external ptrOf
    have := x.isLt
    omega
  have add : mask 64 (↑x.toNat + k * ↑(allocSize (.i 8))) = (x + BitVec.ofInt 64 k).toNat := by
    change mask 64 (↑x.toNat + k * 1) = _
    rw [Int.mul_one]
    have cast (t : Int) : mask 64 t = (BitVec.ofInt 64 t).toNat := by
      rw [mask, BitVec.toNat_ofInt, Int.natCast_pow, show ((2 : Nat) : Int) = 2 from rfl]
    rw [cast]
    rw [BitVec.ofInt_add, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  simp only [gepOf, gepOf.loop, idxVal, pure, beq_self_eq_true,
    ↓reduceIte, blk, ofs, add, empty]
  rw [show ptrOf 1 (x + BitVec.ofInt 64 k).toNat = external (x + BitVec.ofInt 64 k) from rfl, blk]
  rfl

/-- A byte GEP must use the actual tagged entry argument. Both the register
binding and the empty private heap are checked on the current frame. -/
def readStep (a : X86.Cpu) (f : Effect.Frame) : Prop × Effect.Outcome :=
  match f.block.body with
  | ⟨dst, .gep (.i 8) (.reg n) [⟨_, .int _ k⟩]⟩ :: rest =>
    let i := f.fn.params.findIdx fun p => p.1 == n
    let x := BitVec.ofNat 64 (argument a i)
    (f.rt.get n = some (.word (external x)) ∧ f.rt.mem = Mem.empty,
      .tau (Effect.resume f rest (f.rt.bindResult dst (.word (external (x + BitVec.ofInt 64 k))))))
  | _ => (True, request f)

private theorem local_frame {f : Effect.Frame} {dst i rest t}
    (body : f.block.body = ⟨dst, i⟩ :: rest)
    (localOp : Effect.internal f.rt i = true)
    (eval : applyInstr f.rt dst i = some t) :
    Effect.next resolve f = .tau (Effect.resume f rest t) := by
  simp only [Effect.next, body, localOp, ↓reduceIte, eval]

theorem readGep {f : Effect.Frame} {dst n elem steps rest x v indices}
    (body : f.block.body = ⟨dst, .gep elem (.reg n) steps⟩ :: rest)
    (reg : f.rt.get n = some (.word x))
    (vals : steps.mapM (fun s => evalScalar f.rt s.ty.bits s.value) = some indices)
    (valid : indices.contains Scalar.poison = false)
    (addr : gepOf f.rt.mem elem x f.rt steps = some v) :
    Effect.next resolve f = .tau (Effect.resume f rest (f.rt.bindResult dst (.word v))) := by
  apply local_frame body rfl
  simp [applyInstr, vals, valid, Scalar.concrete, addr,
    show evalScalar f.rt 64 (.reg n) = some (.word x) from reg,
    show (Scalar.word x == Scalar.poison) = false from rfl]

theorem readStep_eq {a f} (ok : (readStep a f).1) :
    (readStep a f).2 = Effect.next resolve f := by
  unfold readStep at *
  split at * <;> try exact request_eq f
  next dst n ty w k rest body =>
    obtain ⟨reg, empty⟩ := ok
    exact (readGep (indices := [.word (mask ty.bits k)]) body reg rfl rfl (external_gep _ empty _ _ _ _)).symm

/-- A finite sequence of local steps and ordinary reads. Every reply uses
the same entry memory. No store, fault or poison return can close a path. -/
def readReturn (a : X86.Cpu) (k : Nat → Prop) : Nat → Control → Prop
  | fuel+1, .running f =>
    (readStep a f).1 ∧
    match (readStep a f).2 with
    | .tau y => readReturn a k fuel y
    | .vis (.load .normal p n .none) cont => readReturn a k fuel (cont (reply a.mem p n))
    | .ret (.word v) => k v
    | _ => False
  | _, _ => False

theorem readReturn_sound {a k fuel x} (ok : readReturn a k fuel x) (u : SSA.State)
    (ctrl : SSA.control u = x) :
    SSA.result u = none ∧ ∃ v t, k v ∧ SSA.control t = .halted (.word v) ∧
      (silent (src a.mem)).step u .tau t := by
  induction fuel generalizing x u with
  | zero => contradiction
  | succ fuel ih =>
    cases x with
    | halted | faulted => contradiction
    | running f =>
      refine ⟨by simp [SSA.result, ctrl], ?_⟩
      have follow (y) (edge : (src a.mem).step u .tau (SSA.set u y)) (rest : readReturn a k fuel y) :
          ∃ v t, k v ∧ SSA.control t = .halted (.word v) ∧ (silent (src a.mem)).step u .tau t := by
        obtain ⟨_, v, t, good, halt, _, n, path⟩ := ih rest (SSA.set u y)
          (by simp [SSA.control, SSA.set, Effect.setControl])
        exact ⟨v, t, good, halt, rfl, n+1, by rw [List.replicate_succ]; exact .step edge path⟩
      rw [readReturn] at ok
      obtain ⟨valid, rest⟩ := ok
      rw [readStep_eq valid] at rest
      split at rest
      · next y h => exact follow y (.tau u f y ctrl h) rest
      · next p n cont h => exact follow _ (.vis u u f _ cont _ _ ctrl h ⟨p, n, rfl, rfl, rfl, rfl⟩) rest
      · next v h => exact ⟨v, _, rest, by simp [SSA.control, Effect.setControl], rfl, 1,
          Steps.single (.ret u f (.word v) ctrl h)⟩
      · contradiction

def Check (f : Fn) (pc : Nat) (xs : Chunks) (obj : Option Object) (g : Solver.Binary.Graph)
    (bounds : Option (Nat × Nat) := none) : Prop :=
  ∀ cpu : X86.Cpu,
    let a := { cpu with ms := none, rip := BitVec.ofNat 64 pc }
    match entry f a obj with
    | some x => readReturn a (fun v => bounded bounds v (binary g f.ret.bits v (a.regs.get .rsp) xs.length a))
        (f.blocks.foldl (fun n b => n + b.body.length + 1) 0) x
    | none => False

def Universal (file : File) (f : Fn) (pc : Nat) (xs : Chunks) (obj : Option Object)
    (bounds : Option (Nat × Nat) := none) : Prop :=
  Installed file f pc xs ∧ linked file f obj = true ∧
  ∃ img, parse file.bytes false = some img ∧
  ∀ a : X86.Cpu, a.stopped = false → a.rip.toNat = pc →
    X86.canonical (a.readMem .q (a.regs.get .rsp)) = true →
    LinkedStack.AtEntry f (inputs f a) (runtime obj) fun x =>
      ∀ before u, ∃ (ns : List Nat) (v : Nat) (z : System), ns.length ≤ xs.length ∧
        let s := initial (load img before) a ns
        bounded bounds v (ObservedReturn (src a.mem) f.ret.bits v s (SSA.set u x)) ∧
        Run s (List.replicate ns.length .tau) z ∧ returned (a.regs.get .rsp) (target (arch s)) z

theorem sound {file f pc xs obj g bounds} (link : Installed file f pc xs)
    (data : linked file f obj = true)
    (lift : Solver.Binary.lift (Solver.Binary.layout pc xs) = some g)
    (valid : Check f pc xs obj g bounds) : Universal file f pc xs obj bounds := by
  obtain ⟨img, parsed, raw⟩ := link.2
  refine ⟨link, data, img, parsed, fun a live rip canon => ?_⟩
  have ok := valid a
  have eq : { a with ms := none, rip := BitVec.ofNat 64 pc } = a := by
    have run : a.ms = none := by simpa [X86.Cpu.stopped] using live
    rw [← rip, BitVec.ofNat_toNat, BitVec.setWidth_eq, ← run]
  dsimp only at ok
  rw [eq] at ok
  split at ok <;> try contradiction
  next x enter =>
    refine ⟨x, (entry_sound enter).2, fun before u => ?_⟩
    obtain ⟨empty, v, t, code, halt, path⟩ := readReturn_sound ok (SSA.set u x)
      (by simp [SSA.control, SSA.set, Effect.setControl])
    obtain ⟨code, range⟩ := (bounded_iff ..).mp code
    obtain ⟨ns, pos, len, exec⟩ := binary_sound lift
      (Solver.Binary.Control.bound_chunks (raw before)) live canon code
    obtain ⟨z, run, ret, out⟩ := exec (initial (load img before) a ns) rfl rfl rfl
    refine ⟨ns, v, z, len, (bounded_iff ..).mpr ⟨observed_return ?_ ?_, range⟩, run, ret⟩
    · rw [← Nat.sub_add_cancel pos] at run
      exact align_return run empty (by simp [agree, out, SSA.result, halt]) path
    · exact SSA.validFor (deterministic a.mem) v _ trivial ⟨t, ⟨_, path.2.choose_spec⟩, halt⟩
end Load

namespace Spill

/-- One eight-byte push, then an arbitrary read-only suffix. The suffix
has to restore RSP and consume the original return address. -/
def pushed (a : X86.Cpu) (x : X86.Operand) (n : Nat) : X86.Cpu :=
  let pc := a.rip + BitVec.ofNat 64 n
  (a.push .q (a.readOperand .q pc x)).setRip pc

/-- Verify each landing instruction and the precise spill operand before
running the read-only suffix. The next fetch may not wrap around. -/
def prologue (x : X86.Operand) : Nat → Chunks → Bool
  | _, [] => false
  | pc, bs :: rest =>
    if Solver.Binary.decode bs = some (.user ⟨.endbr64, bs.length⟩) then
      decide (pc + bs.length < 2^64) && prologue x (pc + bs.length) rest
    else decide (Solver.Binary.decode bs = some (.user ⟨.push .q x, bs.length⟩) ∧
        (X86.Op.push .q x).lockIllegal = false)

def enterFrame (g : Solver.Binary.Graph) (w v : Nat) (x : X86.Operand) : Chunks → X86.Cpu → Prop
  | [], _ => False
  | bs :: rest, a =>
    if Solver.Binary.decode bs = some (.user ⟨.endbr64, bs.length⟩) then
      enterFrame g w v x rest (a.setRip (a.rip + BitVec.ofNat 64 bs.length))
    else binary g w v (a.regs.get .rsp) rest.length (pushed a x bs.length)

def Check (f : Fn) (pc : Nat) (xs : Chunks) (fuel : Nat) (g : Solver.Binary.Graph)
    (x : X86.Operand) : Prop :=
  ∀ (cpu : X86.Cpu) (rt : Rt),
    let a := { cpu with ms := none, rip := BitVec.ofNat 64 pc }
    match Effect.enter f (arguments f a) rt with
    | none => False
    | some c => source (fun v => enterFrame g f.ret.bits v x xs a) fuel c

def frame (s t : System) : Prop :=
  t.memory = s.memory ∧ LinkedStack.preserves ((arch s).isa.regs.get .rsp) 8
    (arch s).isa.mem (arch t).isa.mem

theorem frame_prefix {s t z tr} (edge : issue s = some (.tau, t))
    (slot : frame s t) (run : Run t tr z) :
    ∀ y, Reachable machine s y → frame s y := by
  rintro y ⟨ts, path⟩
  cases path with
  | refl => exact ⟨rfl, fun _ _ => rfl⟩
  | step first rest =>
    obtain ⟨_, rfl⟩ := unique edge _ _ first
    obtain ⟨⟨mem, data⟩, _⟩ := run.prefix_run rest
    exact ⟨mem.trans slot.1, data.symm ▸ slot.2⟩

def Universal (file : File) (f : Fn) (pc : Nat) (xs : Chunks) : Prop :=
  Installed file f pc xs ∧
  ∃ img, parse file.bytes false = some img ∧
  ∀ a : X86.Cpu, a.stopped = false → a.rip.toNat = pc →
    X86.canonical (a.readMem .q (a.regs.get .rsp)) = true →
    ∀ rt, LinkedStack.AtEntry f (arguments f a) rt fun x =>
      ∀ before u, ∃ (ns : List Nat) (v : Nat) (z : System), ns.length ≤ xs.length ∧
        let s := initial (load img before) a ns
        ObservedReturn SSA.source f.ret.bits v s (SSA.set u x) ∧
        (∀ y, Reachable machine s y → frame s y) ∧
        Steps machine s (List.replicate ns.length .tau) z ∧ widths z = [] ∧
        returned (a.regs.get .rsp) (target (arch s)) z

private theorem execute {g code w v mem x pc xs} {a : X86.Cpu} {u t : SSA.State}
    (lift : Solver.Binary.lift code = some g) (bound : Bound code mem)
    (live : a.stopped = false) (rip : a.rip.toNat = pc)
    (canon : X86.canonical (a.readMem .q (a.regs.get .rsp)) = true)
    (first : prologue x pc xs = true) (raw : fetch mem pc xs.flatten.length = xs.flatten)
    (ok : enterFrame g w v x xs a) (empty : SSA.result u = none)
    (halt : SSA.control t = .halted (.word v)) (path : (silent SSA.source).step u .tau t) :
    ∃ ns : List Nat, ns.length ≤ xs.length ∧ ∀ s : System, s.memory = mem →
      (arch s).isa = a → widths s = ns → ∃ z,
        ObservedReturn SSA.source w v s u ∧
        (∀ y, Reachable machine s y → frame s y) ∧
        Steps machine s (List.replicate ns.length .tau) z ∧ widths z = [] ∧
        returned (a.regs.get .rsp) (target (arch s)) z := by
  induction xs generalizing pc a with
  | nil => contradiction
  | cons bs rest ih =>
    rw [List.flatten_cons, List.length_append] at raw
    have splitBytes := List.take_append_drop bs.length (fetch mem pc (bs.length + rest.flatten.length))
    rw [fetch_take _ _ _ _ (Nat.le_add_right ..), fetch_drop, Nat.add_sub_cancel_left, raw] at splitBytes
    obtain ⟨front, back⟩ := List.append_inj splitBytes (fetch_length ..)
    rw [← rip] at front
    rw [prologue] at first
    rw [enterFrame] at ok
    split at first
    · next dec =>
      rw [ite_eq_left dec] at ok
      obtain ⟨fits, check⟩ := Bool.and_eq_true_iff.mp first
      let b := a.setRip (a.rip + BitVec.ofNat 64 bs.length)
      have nextpc : b.rip.toNat = pc + bs.length := by
        have h := of_decide_eq_true fits
        simp only [b, X86.Cpu.setRip, BitVec.toNat_add, BitVec.toNat_ofNat, rip, Nat.add_mod_mod,
          Nat.mod_eq_of_lt h]
      obtain ⟨ns, len, exec⟩ := ih (a := b) live nextpc canon check back ok
      refine ⟨bs.length :: ns, Nat.succ_le_succ len, ?_⟩
      rintro s memory rfl lens
      let y := put s (retire (arch s) b) ns
      have edge : issue s = some (.tau, y) := by
        have e := issue_of_fetch lens live (memory ▸ front) dec (.inl (by simp))
        have step : X86.step ⟨.endbr64, bs.length⟩ (arch s).isa = b := by
          simp [X86.step, live, b]
        change issue s = some (.tau, put s (retire (arch s) (X86.step ⟨.endbr64, bs.length⟩ (arch s).isa)) ns) at e
        rwa [step] at e
      obtain ⟨z, obs, framed, steps, last, ret⟩ := exec y memory rfl rfl
      refine ⟨z, observed_return (.move ?_ trivial edge (unique edge)
        ⟨rfl, 0, .refl _⟩ obs.1) obs.2.1, ?_, ?_, last, ret⟩
      · simp [agree, empty, output, lens]
      · rintro q ⟨tr, reach⟩
        cases reach with
        | refl => exact ⟨rfl, fun _ _ => rfl⟩
        | step head tail =>
          obtain ⟨_, rfl⟩ := unique edge _ _ head
          exact framed q ⟨_, tail⟩
      · rw [List.length_cons, List.replicate_succ]
        exact .step edge steps
    · next dec =>
      rw [ite_eq_right dec] at ok
      have first := of_decide_eq_true first
      let b := pushed a x bs.length
      have keep : LinkedStack.preserves (a.regs.get .rsp) 8 a.mem b.mem := by
        have h := LinkedStack.spill (base := a.regs.get .rsp) (off := -8) (z := .q)
          (slots := []) (peak := 8) (m := a.mem)
          (a.readOperand .q (a.rip + BitVec.ofNat 64 bs.length) x)
          (by decide +kernel) (by simp [LinkedStack.intact])
        simpa only [b, pushed, X86.Cpu.push, X86.Cpu.writeMem, X86.Cpu.setReg, X86.Cpu.setRip,
          show BitVec.ofNat 64 X86.Size.q.bytes = 8 from rfl, BitVec.sub_eq_add_neg] using h.1
      have saved : b.readMem .q (a.regs.get .rsp) = a.readMem .q (a.regs.get .rsp) :=
        LinkedStack.callerWord (by decide) keep
      obtain ⟨ns, pos, len, exec⟩ := binary_sound (a := b) lift bound live (saved.symm ▸ canon) ok
      refine ⟨bs.length :: ns, Nat.succ_le_succ len, ?_⟩
      rintro s memory rfl lens
      let y := put s (retire (arch s) b) ns
      have cpu : (arch y).isa = b := rfl
      have edge : issue s = some (.tau, y) := by
        have e := issue_of_fetch (s := s) (ns := ns) lens live (memory ▸ front) first.1 (.inl (by simp))
        have step : X86.step ⟨.push .q x, bs.length⟩ (arch s).isa = b := by
          simp only [X86.step, live, first.2, Bool.false_eq_true, ite_false]; rfl
        change issue s = some (.tau, put s (retire (arch s) (X86.step ⟨.push .q x, bs.length⟩ (arch s).isa)) ns) at e
        rwa [step] at e
      obtain ⟨z, run, ret, out⟩ := exec y memory cpu rfl
      rw [saved] at ret
      refine ⟨z, observed_return ?_ ?_,
        frame_prefix edge ⟨rfl, keep⟩ run, ?_, run.terminal, ret⟩
      · refine .move ?_ trivial edge (unique edge) ⟨rfl, 0, .refl _⟩ ?_
        · simp [agree, empty, output, lens]
        rw [← Nat.sub_add_cancel pos] at run
        exact align_return run empty (by simp [agree, out, SSA.result, halt]) path
      · exact SSA.valid v _ trivial ⟨t, ⟨_, path.2.choose_spec⟩, halt⟩
      · rw [List.length_cons, List.replicate_succ]
        exact .step edge run.steps

theorem sound {file f pc xs fuel g x} (link : Installed file f pc xs)
    (lift : Solver.Binary.lift (Solver.Binary.layout pc xs) = some g)
    (first : prologue x pc xs = true)
    (valid : Check f pc xs fuel g x) : Universal file f pc xs := by
  obtain ⟨img, parsed, raw⟩ := link.2
  refine ⟨link, img, parsed, fun a live rip canon rt => ?_⟩
  have ok := valid a rt
  have eq : { a with ms := none, rip := BitVec.ofNat 64 pc } = a := by
    have run : a.ms = none := by simpa [X86.Cpu.stopped] using live
    rw [← rip, BitVec.ofNat_toNat, BitVec.setWidth_eq, ← run]
  dsimp only at ok
  rw [eq] at ok
  split at ok <;> try contradiction
  next c enter =>
    refine ⟨c, enter, fun before u => ?_⟩
    obtain ⟨v, t, code, halt, path⟩ := source_sound ok (SSA.set u c)
      (by simp [SSA.control, SSA.set, Effect.setControl])
    have empty : SSA.result (SSA.set u c) = none := by
      unfold Effect.enter at enter
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure] at enter
      obtain ⟨_, _, hx⟩ := enter
      cases hx
      simp [SSA.result, SSA.control, SSA.set, Effect.setControl]
    obtain ⟨ns, len, exec⟩ := execute lift (Solver.Binary.Control.bound_chunks (raw before))
      live rip canon first (raw before) code empty halt path
    obtain ⟨z, done⟩ := exec (initial (load img before) a ns) rfl rfl rfl
    exact ⟨ns, v, z, len, done⟩

end Spill

namespace Modular

/-- Argument widths accompany the extracted call, whose arguments are untyped.
The binding is checked in the caller's own ELF symbol table. -/
structure Target where
  name : String
  pc : Nat
  size : Nat
  table : Nat
  slot : Nat
  widths : List Nat
  direct : Bool
  optional : Bool
  spill : Bool

inductive Action where
  | skip
  | store (z : X86.Size) (p x : X86.Val)
  | invoke (dst : Target) (entry : X86.Cpu)

def argsMatch (r : Rt) (a : X86.Cpu) : Nat → List Nat → List Val → Prop
  | _, [], [] => True
  | i, w :: ws, v :: vs =>
    match evalVal r w v with
    | some x => maskU w x = maskU w (argument a i) ∧ argsMatch r a (i+1) ws vs
    | none => False
  | _, _, _ => False

def matchesCall (f : Effect.Frame) (d : Target) (a : X86.Cpu) : Prop :=
  match f.block.body with
  | ⟨_, .call c⟩ :: _ => argsMatch f.rt a 0 d.widths c.args
  | _ => False

def handle (m : X86.Mem) (post : X86.Cpu) : Effect.Handler port := fun s _ req res l t =>
  l = .tau ∧ t = s ∧
  res = (match req with
    | .load .normal p n .none => Load.reply m p n
    | .store .normal .. => .unit
    | .call _ => .word (UInt64.ofBitVec (post.regs.get .rax))
    | _ => .faulted "unsupported effect")

def src (m : X86.Mem) (post : X86.Cpu) := Effect.machine port Load.resolve (handle m post) 0

theorem deterministic (m post) (a : SSA.State) (l : Label) (b : SSA.State)
    (k : Label) (c : SSA.State) (x : (src m post).step a l b) (y : (src m post).step a k c) : b = c := by
  cases x <;> cases y <;> simp_all [handle] <;> grind

def event (act : Action) (f : Effect.Frame) (req : EffectRequest) : Prop :=
  match act, req with
  | .store z p x, .store .normal q n v .none =>
    q.toBitVec.toNat = p.toNat ∧ n = z.bytes ∧ v.toBitVec.toNat = x.toNat
  | .invoke d a, .call name => name = d.name ∧ matchesCall f d a
  | _, _ => False

def pending : Action → Bool
  | .skip => false
  | _ => true

/-- Exactly one pending effect must occur. Reads see the entry bytes and
are permitted only before the effect. -/
def trace (a post : X86.Cpu) (act : Action) (k : Nat → Prop) : Nat → Bool → Control → Prop
  | fuel+1, need, .running f =>
    match f.block.body, f.block.term with
    | [], .cbr c t e =>
      match evalVal f.rt 1 c with
      | some v => fork (v != 0) (trace a post act k fuel need (jump f t))
          (trace a post act k fuel need (jump f e))
      | none => False
    | _, _ =>
      match guarded f with
      | some (c, t, e) => fork c (trace a post act k fuel need t) (trace a post act k fuel need e)
      | none =>
        (Load.readStep a f).1 ∧
        match (Load.readStep a f).2 with
        | .tau y => trace a post act k fuel need y
        | .vis (.load .normal p n .none) cont =>
          need = pending act ∧ trace a post act k fuel need (cont (Load.reply a.mem p n))
        | .vis (.store .normal p n v .none) cont =>
          need = true ∧ event act f (.store .normal p n v .none) ∧
            trace a post act k fuel false (cont .unit)
        | .vis (.call name) cont =>
          if need then event act f (.call name) ∧
            trace a post act k fuel false (cont (.word (UInt64.ofBitVec (post.regs.get .rax)))) else False
        | .ret (.word v) => if need then False else k v
        | _ => False
  | _, _, _ => False

def Visits (m : X86.Mem) (post : X86.Cpu) (act : Action) (u : SSA.State) : Prop :=
  ∃ s f req cont, Reachable (src m post) u s ∧ SSA.control s = .running f ∧
    Effect.next Load.resolve f = .vis req cont ∧ event act f req

theorem trace_sound {a post act k fuel need x} (ok : trace a post act k fuel need x)
    (u : SSA.State) (ctrl : SSA.control u = x) :
    (need = true → Visits a.mem post act u) ∧
    ∃ v t, k v ∧ SSA.control t = .halted (.word v) ∧ (silent (src a.mem post)).step u .tau t := by
  induction fuel generalizing need x u with
  | zero => contradiction
  | succ fuel ih =>
    cases x with
    | halted | faulted => contradiction
    | running f =>
      have follow (y) (edge : (src a.mem post).step u .tau (SSA.set u y))
          (rest : trace a post act k fuel need y) :
          (need = true → Visits a.mem post act u) ∧
          ∃ v t, k v ∧ SSA.control t = .halted (.word v) ∧ (silent (src a.mem post)).step u .tau t := by
        obtain ⟨seen, v, t, good, halt, _, n, path⟩ := ih rest (SSA.set u y)
          (by simp [SSA.control, SSA.set, Effect.setControl])
        refine ⟨fun h => ?_, v, t, good, halt, rfl, n+1, by
          rw [List.replicate_succ]; exact .step edge path⟩
        obtain ⟨s, b, req, cont, ⟨_, run⟩, more⟩ := seen h
        exact ⟨s, b, req, cont, ⟨_, .step edge run⟩, more⟩
      have consume (req cont res) (hit : Effect.next Load.resolve f = .vis req cont)
          (visit : event act f req) (reply : handle a.mem post u 0 req res .tau u)
          (rest : trace a post act k fuel false (cont res)) :
          (need = true → Visits a.mem post act u) ∧
          ∃ v t, k v ∧ SSA.control t = .halted (.word v) ∧ (silent (src a.mem post)).step u .tau t := by
        obtain ⟨_, v, t, good, halt, _, n, path⟩ := ih rest (SSA.set u (cont res))
          (by simp [SSA.control, SSA.set, Effect.setControl])
        refine ⟨fun _ => ⟨u, f, req, cont, .refl _, ctrl, hit, visit⟩, v, t, good, halt, rfl, n+1, ?_⟩
        rw [List.replicate_succ]
        exact .step (.vis u u f _ cont _ _ ctrl hit reply) path
      rw [trace] at ok
      split at ok
      · next c t e body term =>
        split at ok
        · next v val =>
          have go (label) (eq : (if v != 0 then t else e) = label)
              (rest : trace a post act k fuel need (jump f label)) :
              Effect.next Load.resolve f = .tau (jump f label) := by
            simp at eq
            simp [Effect.next, body, term, Effect.localTerm, finish, val, eq, jump]
            unfold jump at rest
            split at rest <;> rename_i hit <;> rw [hit] <;> first | rfl | (cases fuel <;> contradiction)
          cases h : v != 0
          · exact follow _ (.tau u f _ ctrl (go e (by simp [h]) (ok.2 h))) (ok.2 h)
          · exact follow _ (.tau u f _ ctrl (go t (by simp [h]) (ok.1 h))) (ok.1 h)
        · contradiction
      · split at ok
        · next c t e hit =>
          have step := guarded_sound hit Load.resolve
          cases h : c
          · exact follow _ (.tau u f _ ctrl (by simpa [h] using step)) (ok.2 h)
          · exact follow _ (.tau u f _ ctrl (by simpa [h] using step)) (ok.1 h)
        · obtain ⟨valid, rest⟩ := ok
          rw [Load.readStep_eq valid] at rest
          split at rest
          · next y h => exact follow y (.tau u f y ctrl h) rest
          · next p n cont h => exact follow _ (.vis u u f _ cont _ _ ctrl h ⟨rfl, rfl, rfl⟩) rest.2
          · next p n v cont h => exact consume _ _ .unit h rest.2.1 ⟨rfl, rfl, rfl⟩ rest.2.2
          · next name cont h =>
            split at rest <;> try contradiction
            exact consume _ _ _ h rest.1 ⟨rfl, rfl, rfl⟩ rest.2
          · next v h =>
            split at rest <;> try contradiction
            exact ⟨by intro; contradiction, v, _, rest, by
              simp [SSA.control, Effect.setControl], rfl, 1, Steps.single (.ret u f (.word v) ctrl h)⟩
          · contradiction

/-- A finite sequence of fetched instructions, independent of the
continuation's instruction lengths. -/
def Segment (mem : PhysicalMemory) (a b : X86.Cpu) (ns : List Nat) : Prop :=
  ∀ (s : System) rest, s.memory = mem → (arch s).isa = a → widths s = ns ++ rest →
    ∃ t, Steps machine s (List.replicate ns.length .tau) t ∧
      t.memory = mem ∧ (arch t).isa = b ∧ widths t = rest

theorem Segment.refl (mem a) : Segment mem a a [] :=
  fun s _ h e l => ⟨s, .refl _, h, e, l⟩

theorem Segment.trans {mem a b c ns ks} (p : Segment mem a b ns) (q : Segment mem b c ks) :
    Segment mem a c (ns ++ ks) := by
  intro s rest h e l
  rw [List.append_assoc] at l
  obtain ⟨t, run, h', e', l'⟩ := p s _ h e l
  obtain ⟨z, steps, last⟩ := q t _ h' e' l'
  exact ⟨z, by rw [List.length_append, ← List.replicate_append_replicate]; exact run.trans steps, last⟩

theorem fetched {mem g code i} {a : X86.Cpu}
    (lift : Solver.Binary.lift code = some g) (bound : Bound code mem)
    (live : a.stopped = false) (hit : (a.rip.toNat, .user i) ∈ g) :
    ∃ n, Segment mem a (machineStep i a) [n] := by
  obtain ⟨block, member, rip, dec⟩ := (Solver.Binary.lift_exact lift _ _).mp hit
  have bytes := bound block member
  rw [rip] at bytes
  refine ⟨block.bytes.length, ?_⟩
  rintro s ns memory rfl lens
  have edge := issue_of_fetch (s := s) (ns := ns) lens live (memory ▸ bytes) dec (.inl (by simp))
  exact ⟨_, Steps.single edge, memory, machineStep_eq i _ live |>.symm, rfl⟩

def sp (a : X86.Cpu) := a.regs.get .rsp
def dst (a : X86.Cpu) := a.readMem .q (sp a)

/-- Only the ABI-preserved register used in the suffix and the stack and
instruction pointers are restored. Every other field is arbitrary. -/
def resume (post a : X86.Cpu) (pc : X86.Val) : X86.Cpu :=
  { post with
    rip := pc, ms := none,
    regs := (post.regs.set .rsp (sp a + 8)).set .rbx (a.regs.get .rbx) }

/-- The callee executes a nonempty trace from the actual transfer target.
RAX supplies the SSA response. The caller's return slot must survive. -/
def Callee (mem : PhysicalMemory) (entry out : X86.Cpu) : Prop :=
  ∃ n ns, Segment mem entry out (n :: ns) ∧ out.rip = dst entry ∧ sp out = sp entry + 8

def Frame (a b : X86.Cpu) := LinkedStack.preserves (sp a) 16 a.mem b.mem

theorem frame_push {a b : X86.Cpu} (h : Frame a b) (v : X86.Val)
    (slot : sp b = sp a ∨ sp b = sp a - 8) :
    LinkedStack.preserves (sp a) 16 a.mem (b.mem.writeSize .q (sp b - 8) v) := by
  have keep (off : X86.Val) (ok : LinkedStack.writable 16 [] .q off = true) :
      LinkedStack.preserves (sp a) 16 a.mem (b.mem.writeSize .q (sp a + off) v) :=
    fun x hx => ((LinkedStack.spill (base := sp a) (m := b.mem) v ok
      (by simp [LinkedStack.intact])).1 x hx).trans (h x hx)
  rcases slot with eq | eq
  · rw [eq, BitVec.sub_eq_add_neg]
    exact keep (-8) (by decide +kernel)
  · rw [eq, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    exact keep (-8 + -8) (by decide +kernel)

def Outside (z : X86.Size) (p : X86.Val) (m t : X86.Mem) : Prop :=
  ∀ q, q ∉ X86.Mem.span z p → t.read q = m.read q

theorem write_frame (m : X86.Mem) (z : X86.Size) (p v : X86.Val) :
    Outside z p m (m.writeSize z p v) := by
  intro q miss
  apply Solver.Binary.Transfer.frame 1 ⟨.fill, z, false, p, 0, v⟩ m
  simpa [Solver.Binary.Transfer.writes] using miss

def Separate (a : X86.Cpu) (z : X86.Size) (p : X86.Val) :=
  ∀ q ∈ X86.Mem.span .q (sp a), q ∉ X86.Mem.span z p

theorem saved {a : X86.Cpu} {z p v} (sep : Separate a z p) :
    (a.mem.writeSize z p v).readSize .q (sp a) = dst a := by
  apply X86.Mem.readN_congr
  intro i hi
  exact write_frame _ _ _ _ _ (sep _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))

/-- The transfer point is after MOV or CALL, at the tail target, or
immediately before RET on the branch that bypassed the call. -/
structure Cut where
  cpu : X86.Cpu
  act : Action
  back : Option X86.Val

def landing (d : Option Target) (a : X86.Cpu) (pushed : Bool)
    (back : Option X86.Val) (k : Cut → Prop) : Prop :=
  match d with
  | none => False
  | some t => t.direct = back.isSome ∧ t.spill = pushed ∧ a.rip.toNat = t.pc ∧
    k ⟨a, .invoke t a, back⟩

def bypass (d : Option Target) (a : X86.Cpu) (k : Cut → Prop) : Prop :=
  match d with
  | some t => t.optional = true ∧ k ⟨a, .skip, none⟩
  | none => False

def walk (g : Solver.Binary.Graph) (d : Option Target) (start : X86.Cpu)
    (k : Cut → Prop) : Nat → Bool → X86.Cpu → Prop
  | 0, _, _ => False
  | n+1, pushed, a =>
    match g.find? (fun b => b.1 == a.rip.toNat) with
    | none => sp a = sp start ∧ landing d a pushed none k
    | some b =>
      match b.2 with
      | .user i =>
        let pc := BitVec.ofNat 64 b.1 + BitVec.ofNat 64 i.len
        let c := machineStep i a
        match i.op with
        | .ret => bypass d a k
        | .jcc cc off =>
          fork (cc.eval a.flags)
            (X86.canonical (pc + off) = true ∧ walk g d start k n pushed (a.setRip (pc + off)))
            (walk g d start k n pushed (a.setRip pc))
        | .push .q x =>
          sp a = sp start ∧ c.stopped = false ∧
          c.mem = a.mem.writeSize .q (sp a - 8) (a.readOperand .q pc x) ∧
          walk g d start k n true c
        | .jmp (.rel off) =>
          X86.canonical (pc + off) = true ∧ walk g d start k n pushed (a.setRip (pc + off))
        | .call (.rel off) =>
          sp a = (if pushed then sp start - 8 else sp start) ∧ X86.canonical (pc + off) = true ∧
          landing d ((a.push .q pc).setRip (pc + off)) pushed (some pc) k
        | .mov z (.mem ea) x =>
          let p := ea.addr a pc
          let v := a.readOperand z pc x
          d.isNone = true ∧ a.mem = start.mem ∧ c.stopped = false ∧
            c.mem = a.mem.writeSize z p v ∧ k ⟨c, .store z p v, none⟩
        | _ => c.stopped = false ∧ c.mem = a.mem ∧ walk g d start k n pushed c
      | _ => False

/-- Dispatch and the entry frame are fixed before choosing any callee
response. Push the quantifier through both arms of every machine fork. -/
private theorem all_posts {g d start fuel pushed a} (k : X86.Cpu → Cut → Prop) :
    (∀ post, walk g d start (k post) fuel pushed a) ↔
      walk g d start (fun c => ∀ post, k post c) fuel pushed a := by
  have move (p : Prop) (q : X86.Cpu → Prop) :
      (∀ post, p → q post) ↔ (p → ∀ post, q post) :=
    ⟨fun h hp post => h post hp, fun h post hp => h hp post⟩
  induction fuel generalizing a pushed with
  | zero => simp [walk]
  | succ fuel ih =>
    simp only [walk]
    cases h : g.find? (fun b => b.1 == a.rip.toNat) with
    | none => cases d <;> simp [landing, forall_and]
    | some b =>
      dsimp only
      split
      · split <;> cases d <;> simp [fork, landing, bypass, forall_and, move, ih]
      · simp

def Called (mem : PhysicalMemory) (start entry : X86.Cpu) (pc : X86.Val) : Prop :=
  ∃ a ns n off len, Segment mem start a ns ∧ Segment mem a entry [n] ∧
    entry = X86.step ⟨.call (.rel off), len⟩ a ∧ dst entry = pc

def ValidCut (mem : PhysicalMemory) (d : Option Target) (start : X86.Cpu) (c : Cut) : Prop :=
  c.cpu.stopped = false ∧ (∃ ns, Segment mem start c.cpu ns) ∧
  match c.act with
  | .skip => Frame start c.cpu ∧ ∃ t, d = some t ∧ t.optional = true
  | .store z p v => d = none ∧ c.cpu.mem = start.mem.writeSize z p v
  | .invoke t a => d = some t ∧ c.cpu = a ∧ a.rip.toNat = t.pc ∧ Frame start a ∧
      t.direct = c.back.isSome ∧
      match c.back with
      | some pc => Called mem start a pc
      | none => sp a = sp start

theorem walk_sound {g code mem d start k fuel pushed a ns}
    (lift : Solver.Binary.lift code = some g) (bound : Bound code mem)
    (live : a.stopped = false) (pre : Segment mem start a ns)
    (frame : Frame start a) (ok : walk g d start k fuel pushed a) :
    ∃ c, ValidCut mem d start c ∧ k c := by
  induction fuel generalizing a ns pushed with
  | zero => contradiction
  | succ fuel ih =>
    rw [walk] at ok
    split at ok
    · obtain ⟨stack, land⟩ := ok
      cases d with
      | none => contradiction
      | some t =>
        obtain ⟨dir, _, pc, good⟩ := land
        exact ⟨⟨a, .invoke t a, none⟩, ⟨live, ⟨_, pre⟩, rfl, rfl, pc, frame, dir, stack⟩, good⟩
    next b hit =>
      split at ok
      next i op =>
        have rip : b.1 = a.rip.toNat := by simpa using List.find?_some hit
        have member : (b.1, b.2) ∈ g := List.mem_of_find?_eq_some hit
        rw [op, rip] at member
        obtain ⟨n, edge⟩ := fetched lift bound live member
        have next := pre.trans edge
        dsimp only at ok
        rw [rip, BitVec.ofNat_toNat, BitVec.setWidth_eq] at ok
        split at ok
        · cases d with
          | none => contradiction
          | some t => exact ⟨⟨a, .skip, none⟩, ⟨live, ⟨_, pre⟩, frame, t, rfl, ok.1⟩, ok.2⟩
        · next cc off instr =>
          rw [machineStep_eq i _ live] at next
          rcases i with ⟨o, len⟩
          change o = _ at instr
          subst o
          cases h : cc.eval a.flags
          · have eq : X86.step ⟨.jcc cc off, len⟩ a = a.setRip (a.rip + BitVec.ofNat 64 len) := by
              simp [X86.step, live, h]
            rw [eq] at next
            exact ih (a := a.setRip (a.rip + BitVec.ofNat 64 len)) live next frame (ok.2 h)
          · obtain ⟨can, rest⟩ := ok.1 h
            have eq : X86.step ⟨.jcc cc off, len⟩ a = a.setRip (a.rip + BitVec.ofNat 64 len + off) := by
              simp [X86.step, live, h, X86.Cpu.setRipChecked, can]; rfl
            rw [eq] at next
            exact ih (a := a.setRip (a.rip + BitVec.ofNat 64 len + off)) live next frame rest
        · obtain ⟨spEq, active, data, rest⟩ := ok
          refine ih active next ?_ rest
          unfold Frame
          rw [data]
          exact frame_push frame _ (.inl spEq)
        · next off instr =>
          obtain ⟨can, rest⟩ := ok
          rw [machineStep_eq i _ live] at next
          rcases i with ⟨o, len⟩
          change o = _ at instr
          subst o
          have eq : X86.step ⟨.jmp (.rel off), len⟩ a = a.setRip (a.rip + BitVec.ofNat 64 len + off) := by
            simp [X86.step, live, X86.Cpu.setRipChecked, can]; rfl
          rw [eq] at next
          exact ih (a := a.setRip (a.rip + BitVec.ofNat 64 len + off)) live next frame rest
        · next off instr =>
          obtain ⟨stack, can, land⟩ := ok
          cases d with
          | none => contradiction
          | some t =>
            obtain ⟨dir, _, pc, good⟩ := land
            rcases i with ⟨o, len⟩
            change o = _ at instr
            subst o
            let nr := a.rip + BitVec.ofNat 64 len
            have eq : X86.step ⟨.call (.rel off), len⟩ a = (a.push .q nr).setRip (nr + off) := by
              simp [X86.step, live, can, nr]
            rw [machineStep_eq _ a live, eq] at edge next
            refine ⟨_, ?_, good⟩
            refine ⟨live, ⟨_, next⟩, rfl, rfl, pc, ?_, dir, a, ns, n, off, len, pre, edge, eq.symm, ?_⟩
            · exact frame_push frame nr (by split at stack <;> simp [stack])
            · exact readBack a.mem (sp a - 8) nr
        · obtain ⟨empty, same, active, data, good⟩ := ok
          rw [same] at data
          refine ⟨_, ?_, good⟩
          exact ⟨active, ⟨_, next⟩, Option.isNone_iff_eq_none.mp empty, data⟩
        · obtain ⟨active, same, rest⟩ := ok
          refine ih active next ?_ rest
          unfold Frame
          rw [same]
          exact frame
      · contradiction


def result (g : Solver.Binary.Graph) (w fuel : Nat) (a post : X86.Cpu) (c : Cut) (v : Nat) : Prop :=
  match c.act with
  | .invoke _ b =>
    match c.back with
    | some pc => binary g w v (sp a) fuel (resume post b pc)
    | none => maskU w (post.regs.get .rax).toNat = v
  | _ => binary g w v (sp a) fuel c.cpu

def Check (f : Fn) (pc : Nat) (xs : Chunks) (d : Option Target) (g : Solver.Binary.Graph)
    (bounds : Option (Nat × Nat) := none) : Prop :=
  ∀ cpu post : X86.Cpu,
    let a := { cpu with ms := none, rip := BitVec.ofNat 64 pc }
    match Load.entry f a none with
    | none => False
    | some x => walk g d a (fun c => trace a post c.act
        (fun v => bounded bounds v (result g f.ret.bits xs.length a post c v))
        (f.blocks.foldl (fun n b => n + b.body.length + 1) 0) (pending c.act) x)
        (xs.length + 1) false a

def linked (file : File) : Option Target → Bool
  | none => true
  | some t => file.symbol t.table t.slot t.pc t.size true (some t.name.toUTF8.data.toList)

def Requires (mem : PhysicalMemory) (a post : X86.Cpu) (c : Cut) : Prop :=
  match c.act with
  | .skip => True
  | .store z p _ => Separate a z p
  | .invoke _ b =>
    let out := resume post b (c.back.getD (dst a))
    Callee mem b out ∧ (c.back.isSome = true → out.readMem .q (sp a) = dst a)

def Written (a : X86.Cpu) (act : Action) (z : System) : Prop :=
  match act with
  | .store sz p v => (arch z).isa.mem = a.mem.writeSize sz p v ∧ Outside sz p a.mem (arch z).isa.mem
  | _ => True

def Finished (mem : PhysicalMemory) (a : X86.Cpu) (act : Action) (w v : Nat) : Prop :=
  ∃ ns : List Nat, 0 < ns.length ∧
    let s := initial mem a ns
    ∃ z, Steps machine s (List.replicate ns.length .tau) z ∧
      widths z = [] ∧ returned (sp a) (dst a) z ∧ output w z = some v ∧ Written a act z

private theorem suffix_run {g code mem a b ns w v fuel act}
    (lift : Solver.Binary.lift code = some g) (bound : Bound code mem)
    (pre : Segment mem a b ns) (live : b.stopped = false)
    (canon : X86.canonical (dst a) = true) (savedPC : b.readMem .q (sp a) = dst a)
    (ok : binary g w v (sp a) fuel b)
    (frame : ∀ z, (arch z).isa.mem = b.mem → Written a act z) :
    Finished mem a act w v := by
  obtain ⟨ks, pos, _, exec⟩ := binary_sound lift bound live (savedPC.symm ▸ canon) ok
  obtain ⟨y, steps, memory, cpu, lens⟩ := pre (initial mem a (ns ++ ks)) ks rfl rfl rfl
  obtain ⟨z, run, ret, out⟩ := exec y memory cpu lens
  rw [savedPC] at ret
  have same := (run.prefix_run run.steps).1.2
  rw [cpu] at same
  refine ⟨ns ++ ks, by simp; omega, z, ?_, run.terminal, ret, out, frame z same⟩
  rw [List.length_append, ← List.replicate_append_replicate]
  exact steps.trans run.steps

/-- Compose an actual callee trace between the fetched transfer and
the caller suffix. Tail transfer consumes the original return address. -/
theorem compose {g code mem a post d c w v fuel}
    (lift : Solver.Binary.lift code = some g) (bound : Bound code mem)
    (canon : X86.canonical (dst a) = true) (valid : ValidCut mem d a c)
    (ok : result g w fuel a post c v) (req : Requires mem a post c) :
    Finished mem a c.act w v := by
  rcases c with ⟨b, act, back⟩
  obtain ⟨live, ⟨ns, pre⟩, good⟩ := valid
  cases act with
  | skip =>
    exact suffix_run lift bound pre live canon (LinkedStack.callerWord (by decide) good.1)
      ok (fun _ _ => trivial)
  | store z p x =>
    refine suffix_run lift bound pre live canon ?_ ok ?_
    · unfold X86.Cpu.readMem
      rw [good.2]
      exact saved req
    · intro y eq
      have h := eq.trans good.2
      exact ⟨h, by rw [h]; exact write_frame _ _ _ _⟩
  | invoke t entry =>
    obtain ⟨_, eq, _, _, _, tail⟩ := good
    change b = entry at eq
    subst b
    obtain ⟨⟨n, ks, callee, rip, stack⟩, keep⟩ := req
    have whole := pre.trans callee
    cases back with
    | some pc =>
      exact suffix_run lift bound whole rfl canon (keep rfl) ok (fun _ _ => trivial)
    | none =>
      have eq : sp entry = sp a := by
        -- The tail edge has no private return slot.
        exact tail
      obtain ⟨z, path, _, cpu, last⟩ := whole (initial mem a (ns ++ n :: ks)) [] rfl rfl
        (by simp [initial, widths])
      refine ⟨ns ++ n :: ks, by simp; omega, z, path, last, ?_, ?_, trivial⟩
      · unfold returned
        rw [cpu]
        exact ⟨rfl, stack.trans (by rw [eq])⟩
      · simp only [output, last, List.isEmpty_nil, ↓reduceIte, cpu]
        exact congrArg some ok

/-- Prefix, matched SSA request and result comparison are unconditional.
A write must miss the caller's return slot. A call requires the concrete
callee contract for its actual entry and the supplied return state. -/
def Universal (file : File) (f : Fn) (pc : Nat) (xs : Chunks) (d : Option Target)
    (bounds : Option (Nat × Nat) := none) : Prop :=
  Installed file f pc xs ∧ linked file d = true ∧
  ∃ img, parse file.bytes false = some img ∧
  ∀ a : X86.Cpu, a.stopped = false → a.rip.toNat = pc →
    X86.canonical (dst a) = true →
    LinkedStack.AtEntry f (Load.inputs f a) (Load.runtime none) fun x =>
      ∀ before u, ∃ c,
        let mem := load img before
        let init := SSA.set u x
        ValidCut mem d a c ∧ ∀ post, (pending c.act = true → Visits a.mem post c.act init) ∧
        ∃ v,
        bounded bounds v (∃ t, SSA.control t = .halted (.word v) ∧
          (silent (src a.mem post)).step init .tau t) ∧
        (Requires mem a post c → ∃ (ns : List Nat) (z : System),
          let s := initial mem a ns
          ObservedReturn (src a.mem post) f.ret.bits v s init ∧
          Steps machine s (List.replicate ns.length .tau) z ∧ widths z = [] ∧
          returned (sp a) (dst a) z ∧ Written a c.act z)

theorem sound {file f pc xs d g bounds} (link : Installed file f pc xs)
    (named : linked file d = true)
    (lift : Solver.Binary.lift (Solver.Binary.layout pc xs) = some g)
    (valid : Check f pc xs d g bounds) : Universal file f pc xs d bounds := by
  obtain ⟨img, parsed, raw⟩ := link.2
  refine ⟨link, named, img, parsed, fun a live rip canon => ?_⟩
  have ok := valid a
  have eq : { a with ms := none, rip := BitVec.ofNat 64 pc } = a := by
    have run : a.ms = none := by simpa [X86.Cpu.stopped] using live
    rw [← rip, BitVec.ofNat_toNat, BitVec.setWidth_eq, ← run]
  dsimp only at ok
  rw [eq] at ok
  cases checked : Load.entry f a none with
  | none => have bad := ok a; rw [checked] at bad; contradiction
  | some x =>
    have enter := (Load.entry_sound checked).2
    refine ⟨x, enter, fun before u => ?_⟩
    rw [checked] at ok
    dsimp only at ok
    have uniform := (all_posts (g := g) (d := d) (start := a) (a := a)
      (fuel := xs.length + 1) (pushed := false) (fun post c => trace a post c.act
        (fun v => bounded bounds v (result g f.ret.bits xs.length a post c v))
        (f.blocks.foldl (fun n b => n + b.body.length + 1) 0) (pending c.act) x)).mp ok
    have bound := Solver.Binary.Control.bound_chunks (raw before)
    obtain ⟨c, cut, checked⟩ := walk_sound lift bound live (.refl _ _) (fun _ _ => rfl) uniform
    refine ⟨c, cut, fun post => ?_⟩
    obtain ⟨seen, v, t, good, halt, path⟩ := trace_sound (checked post) (SSA.set u x)
      (by simp [SSA.control, SSA.set, Effect.setControl])
    obtain ⟨code, range⟩ := (bounded_iff ..).mp good
    refine ⟨seen, v, (bounded_iff ..).mpr ⟨⟨t, halt, path⟩, range⟩, fun req => ?_⟩
    obtain ⟨ns, pos, z, steps, last, ret, out, frame⟩ := compose lift bound canon cut code req
    refine ⟨ns, z, observed_return ?_ ?_, steps, last, ret, frame⟩
    · have empty : SSA.result (SSA.set u x) = none := by
        unfold Effect.enter at enter
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure] at enter
        obtain ⟨_, _, hx⟩ := enter
        cases hx
        simp [SSA.result, SSA.control, SSA.set, Effect.setControl]
      rw [← Nat.sub_add_cancel pos] at steps
      exact align_steps steps last empty (by simp [agree, out, SSA.result, halt]) path
    · exact SSA.validFor (deterministic a.mem post) v _ trivial ⟨t, ⟨_, path.2.choose_spec⟩, halt⟩

end Modular

open Lean Meta Elab Tactic

/-- Expose arithmetic on free register projections without unfolding
bit operations into their implementations. The kernel checks conversion
of the resulting proof back to the two original evaluators. -/
private def normalize : Nat → Expr → MetaM Expr
  | 0, _ => throwError "irreducible expression"
  | n+1, e => do
    let e ← whnfCore e
    if let .proj name idx obj := e then
      if let some r ← reduceProj? e then return ← normalize n r
      return mkProj name idx (← whnf obj)
    if e.isAppOfArity ``ite 5 then
      let args := e.getAppArgs
      let cond ← normalize n args[1]!
      if cond.hasFVar then
        return ← mkAppM ``ite #[cond, ← normalize n args[3]!, ← normalize n args[4]!]
      let dec ← whnf (mkApp2 (mkConst ``decide) args[1]! args[2]!)
      if dec.isAppOf ``Bool.true then return ← normalize n args[3]!
      if dec.isAppOf ``Bool.false then return ← normalize n args[4]!
    if e.isFVar || e.isRawNatLit then return e
    if !e.hasFVar then
      let ty ← whnf (← inferType e)
      if ty.isConstOf ``Nat then
        if let some v ← getNatValue? (← whnf e) then return mkNatLit v
      if ty.isAppOf ``BitVec then
        if let some w ← getNatValue? (← whnf ty.appArg!) then
          if let some v ← getNatValue? (← whnf (← mkAppM ``BitVec.toNat #[e])) then
            return toExpr (BitVec.ofNat w v)
      if ty.isConstOf ``Bool || ty.isConstOf ``X86.Size then return ← whnf e
    let fn := e.getAppFn
    if e.isAppOfArity ``decide 2 then return ← mkDecide (← normalize n e.appFn!.appArg!)
    if [``Load.external, ``X86.Mem.readN, ``X86.Mem.readSize, ``X86.Mem.writeSize, ``maskU, ``BitVec.toNat, ``X86.Value.trunc, ``X86.Value.isZero, ``BitVec.ofNat,
        ``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HAnd.hAnd, ``HOr.hOr, ``HXor.hXor,
        ``HShiftRight.hShiftRight, ``HShiftLeft.hShiftLeft, ``ite, ``decide, ``BEq.beq,
        ``OfNat.ofNat, ``HPow.hPow, ``LT.lt, ``LE.le, ``HDiv.hDiv, ``HMod.hMod, ``mask,
        ``Bool.not, ``Bool.or, ``Bool.and, ``Ne, ``Eq, ``bne, ``Neg.neg, ``Complement.complement,
        ``X86.Value.msb, ``X86.Value.sext, ``X86.Value.sar, ``Int.fdiv, ``signedOf].contains (fn.constName?.getD .anonymous) then
      let mut args := e.getAppArgs
      let info ← getFunInfoNArgs fn args.size
      for i in [:args.size] do
        if info.paramInfo[i]!.isExplicit && !(← isType args[i]!) then
          args ← args.modifyM i (normalize n)
      return mkAppN fn args
    if let some r ← unfoldDefinition? e then return ← normalize n r
    return e

private def discharge (ctx : LocalContext) (hs : Array Expr) : Nat → Expr → MetaM Expr
  | 0, _ => throwError "expression depth exceeded"
  | n+1, p => do
    let t ← whnf p
    if t.isConstOf ``True then return mkConst ``True.intro
    if t.isAppOf ``And then
      let a := t.appFn!.appArg!
      let b := t.appArg!
      return ← mkAppM ``And.intro #[← discharge ctx hs n a, ← discharge ctx hs n b]
    if let .forallE _ test body _ := t then
      let guard ← normalize 512 test
      return ← withLocalDeclD `branch guard fun h => do
        mkLambdaFVars #[h] (← discharge ctx (hs.push h) n body)
    if t.isConstOf ``False && !hs.isEmpty then
      let obligation ← mkForallFVars hs t
      let proof ← withLCtx ctx (← getLocalInstances) (mkFreshExprSyntheticOpaqueMVar obligation)
      return mkAppN proof hs
    let some (ty, x, y) := t.eq? | throwError "unsupported path"
    if !(← whnf ty).isConstOf ``Nat then
      if ← observing? (isDefEq x y) <&> (· == some true) then return ← mkEqRefl (← whnf y)
      if let .ok true := Kernel.isDefEq (← getEnv) (← getLCtx) x y then return ← mkEqRefl (← whnf y)
      unless (← whnf ty).isAppOf ``BitVec do throwError "invalid frame or control edge"
    let conclusion ← mkEq (← normalize 512 x) (← normalize 512 y)
    let obligation ← mkForallFVars hs conclusion
    let proof ← withLCtx ctx (← getLocalInstances) (mkFreshExprSyntheticOpaqueMVar obligation)
    return mkAppN proof hs

elab "tv_reduce" : tactic => withMainContext do
  let goal ← getMainGoal
  let term ← discharge (← getLCtx) #[] 512 (← goal.getType)
  goal.assign term
  replaceMainGoal (← getMVars term).toList

theorem truncNat (z : X86.Size) (x : X86.Val) :
    (X86.Value.trunc z x).toNat = x.toNat % 2^z.bits := by
  rw [X86.Value.trunc, BitVec.toNat_and,
    show z.mask.toNat = 2^z.bits - 1 by cases z <;> decide, Nat.and_two_pow_sub_one_eq_mod]

theorem zeroTest (z : X86.Size) (x : X86.Val) :
    X86.Value.isZero z x = decide (x.toNat % 2^z.bits = 0) := by
  apply Bool.eq_iff_iff.mpr
  simp [X86.Value.isZero, ← BitVec.toNat_inj, truncNat]

theorem lowSub (z : X86.Size) (x y : X86.Val) :
    X86.Value.isZero z (X86.Value.trunc z (x - y)) =
      decide (x.toNat % 2^z.bits = y.toNat % 2^z.bits) := by
  rw [zeroTest, truncNat, Nat.mod_mod, BitVec.toNat_sub,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (show z.bits ≤ 64 by cases z <;> decide))]
  have hy := BitVec.isLt y
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff, decide_eq_true_iff]
  cases z <;> simp only [X86.Size.bits] <;> omega

theorem signBit (z : X86.Size) (x : X86.Val) :
    X86.Value.msb z x = decide (2^(z.bits-1) ≤ x.toNat % 2^z.bits) := by
  have eq : X86.Value.msb z x = (x.setWidth z.bits).msb := by
    rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_setWidth]
    cases z <;> rfl
  rw [eq, BitVec.msb_eq_decide, BitVec.toNat_setWidth]

theorem extend (z : X86.Size) (x : X86.Val) :
    X86.Value.sext z x = (x.setWidth z.bits).signExtend 64 := by
  have eq : X86.Value.msb z x = (x.setWidth z.bits).msb := by
    rw [signBit, BitVec.msb_eq_decide, BitVec.toNat_setWidth]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_signExtend, X86.Value.sext, eq]
  simp only [hi, decide_true, Bool.true_and, BitVec.getLsbD_setWidth]
  have bit : z.mask[i] = decide (i < z.bits) := by rw [← BitVec.getLsbD_eq_getElem, X86.Size.mask_getLsbD]
  split <;> rename_i h <;> by_cases low : i < z.bits <;> simp [X86.Value.trunc, bit, low, h, hi]

theorem signedWidth (z : X86.Size) (x : X86.Val) :
    (x.setWidth z.bits).toInt = signedOf z.bits (maskU z.bits x.toNat) := by
  rw [BitVec.toInt_eq_msb_cond, BitVec.msb_eq_decide, BitVec.toNat_setWidth]
  simp [signedOf, maskU, ← Nat.not_lt]
  rfl

theorem lowSigned (z : X86.Size) (y : X86.Val) :
    y.toNat % 2^z.bits = mask z.bits y.toInt := by
  rw [BitVec.toInt_eq_msb_cond]
  split <;> cases z <;> simp [mask, X86.Size.bits] <;> omega

theorem signExtension (z sm : X86.Size) (x : X86.Val) :
    (X86.Value.trunc z (X86.Value.sext sm x)).toNat =
      mask z.bits (signedOf sm.bits (maskU sm.bits x.toNat)) := by
  rw [truncNat, lowSigned, extend, BitVec.toInt_signExtend_of_le (by cases sm <;> decide), signedWidth]

theorem subOffset (x k b : Nat) (h : b ≤ k) : x + k - b = k - b + x := by omega

theorem maskBound (z : X86.Size) (x : Int) :
    mask z.bits x % 2^z.bits = mask z.bits x := by
  apply Nat.mod_eq_of_lt
  cases z <;> simp [mask, X86.Size.bits] <;> omega


theorem xorOnes {w : Nat} (x : BitVec w) (k : Nat) (h : k = 2^w - 1) :
    x ^^^ BitVec.ofNat w k = ~~~x := by
  subst k
  have eq : BitVec.ofNat w (2^w - 1) = BitVec.allOnes w := by
    rw [BitVec.toNat_eq, BitVec.toNat_ofNat, BitVec.toNat_allOnes, Nat.mod_eq_of_lt]
    have := Nat.two_pow_pos w
    omega
  rw [eq]
  exact BitVec.xor_allOnes

theorem arithmeticShift (z : X86.Size) (x : X86.Val) (n : Nat) :
    (X86.Value.sar z x n).toNat =
      mask z.bits ((signedOf z.bits (maskU z.bits x.toNat)).fdiv (2^n)) := by
  have same : X86.Value.signExt z x = X86.Value.sext z x := rfl
  rw [X86.Value.sar, truncNat, lowSigned, same, extend, BitVec.toInt_sshiftRight,
    BitVec.toInt_signExtend_of_le (by cases z <;> decide), signedWidth, Int.shiftRight_eq_div_pow]
  simp [Int.fdiv_eq_ediv, Int.pow_nonneg (by decide : (0 : Int) ≤ 2)]

theorem offsetBV {w : Nat} (a : BitVec w) (k : Nat) : a + BitVec.ofNat w k = BitVec.ofNat w k + a := BitVec.add_comm ..

theorem reduceOffset (x k m : Nat) (_h : m ≤ k) (_pos : 0 < m) :
    (k + x) % m = (k % m + x) % m := by
  exact (Nat.mod_add_mod ..).symm

theorem pointerWord (x : X86.Val) : BitVec.ofNat 64 (maskU 64 x.toNat) = x := by
  rw [maskU, Nat.mod_eq_of_lt x.isLt, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem andMax (x y m k : Nat) (hk : k + 1 = m) :
    (x % m &&& y % m = k) ↔ x % m = k ∧ y % m = k := by
  subst m
  constructor
  · intro h
    have l := Nat.and_le_left (n := x % (k+1)) (m := y % (k+1))
    have r := Nat.and_le_right (n := x % (k+1)) (m := y % (k+1))
    have hx : x % (k+1) < k+1 := Nat.mod_lt x (Nat.succ_pos k)
    have hy : y % (k+1) < k+1 := Nat.mod_lt y (Nat.succ_pos k)
    omega
  · rintro ⟨a, b⟩
    rw [a, b, Nat.and_self]

theorem andLow (x k : Nat) (hk : 2 ^ (k+1).log2 = k+1) :
    k &&& x = x % (k+1) := by
  have eq := Nat.and_two_pow_sub_one_eq_mod x (k+1).log2
  rw [hk, Nat.add_sub_cancel, Nat.and_comm] at eq
  exact eq

theorem xorZero (x y : Nat) : x ^^^ y = 0 ↔ x = y := by
  constructor
  · intro h
    have eq := congrArg (fun v => v ^^^ y) h
    simpa [Nat.xor_assoc] using eq
  · rintro rfl
    exact Nat.xor_self _

theorem wordMod (x : X86.Val) : x.toNat % 18446744073709551616 = x.toNat :=
  Nat.mod_eq_of_lt x.isLt

theorem signedSub (z : X86.Size) (x y : X86.Val) :
    let s := X86.Value.msb z (X86.Value.trunc z (x - y))
    (s != ((X86.Value.msb z x != X86.Value.msb z y) && (s != X86.Value.msb z x))) =
      decide (signedOf z.bits (maskU z.bits x.toNat) < signedOf z.bits (maskU z.bits y.toNat)) := by
  have flag (a b c : Bool) : (c != ((a != b) && (c != a))) = if a = b then c else a := by
    cases a <;> cases b <;> cases c <;> rfl
  dsimp only
  apply Bool.eq_iff_iff.mpr
  rw [flag]
  split <;> simp only [decide_eq_true_iff]
  all_goals
    have := x.isLt
    have := y.isLt
    simp only [signBit, truncNat, Nat.mod_mod, BitVec.toNat_sub, signedOf, maskU, decide_eq_decide] at *
    rw [decide_eq_true_iff]
    by_cases hx : x.toNat % 2^z.bits < 2^(z.bits-1) <;>
      by_cases hy : y.toNat % 2^z.bits < 2^(z.bits-1) <;>
      simp only [hx, hy, ↓reduceIte] <;> cases z <;> simp only [X86.Size.bits] at * <;> omega

theorem signedGe (z : X86.Size) (x y : X86.Val) :
    let s := X86.Value.msb z (X86.Value.trunc z (x - y))
    (s == ((X86.Value.msb z x != X86.Value.msb z y) && (s != X86.Value.msb z x))) =
      !decide (signedOf z.bits (maskU z.bits x.toNat) < signedOf z.bits (maskU z.bits y.toNat)) := by
  rw [← signedSub]
  exact (Bool.not_not _).symm


theorem fieldMask (x k n j : Nat) (span : k + 2^j = 2^n) (aligned : k % 2^j = 0) :
    k &&& x = x % 2^n - x % 2^j := by
  have pos := Nat.two_pow_pos j
  have combine (a b : Nat) (ha : a % 2^j = 0) (hb : b < 2^j) :
      a ||| b = a + b := by
    have eq := Nat.mod_add_div a (2^j)
    rw [ha, Nat.zero_add] at eq
    exact eq ▸ (Nat.two_pow_add_eq_or_of_lt hb (a / 2^j)).symm
  have top := combine k (2^j-1) aligned (by omega)
  rw [show k + (2^j - 1) = 2^n-1 by omega] at top
  have eq := congrArg (fun y => x &&& y) top
  simp only [Nat.and_or_distrib_left, Nat.and_two_pow_sub_one_eq_mod] at eq
  rw [combine _ _ (by rw [Nat.and_mod_two_pow, aligned, Nat.and_zero]) (Nat.mod_lt x pos)] at eq
  rw [Nat.and_comm]
  omega

theorem field (x k : Nat)
    (ok : k + 2^((2^(k.log2+1)-k).log2) = 2^(k.log2+1))
    (aligned : k % 2^((2^(k.log2+1)-k).log2) = 0) :
    k &&& x = x % 2^(k.log2+1) - x % 2^((2^(k.log2+1)-k).log2) :=
  fieldMask _ _ _ _ ok aligned

theorem fieldRight (x k : Nat)
    (ok : k + 2^((2^(k.log2+1)-k).log2) = 2^(k.log2+1))
    (aligned : k % 2^((2^(k.log2+1)-k).log2) = 0) :
    x &&& k = x % 2^(k.log2+1) - x % 2^((2^(k.log2+1)-k).log2) := by
  rw [Nat.and_comm, field _ _ ok aligned]

theorem packed (x y n : Nat) (h : 2^n.log2 = n) :
    (x % n) &&& y = (x % n) &&& (y % n) := by
  have eq := Nat.and_mod_two_pow (a := x % n) (b := y) (n := n.log2)
  have lt := Nat.mod_lt x (show 0 < n by rw [← h]; exact Nat.two_pow_pos _)
  rw [h, Nat.mod_mod, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_left lt)] at eq
  exact eq

theorem xorMod (x y : Nat) :
    (x ^^^ y) % 18446744073709551616 = x % 18446744073709551616 ^^^ y % 18446744073709551616 :=
  Nat.xor_mod_two_pow (n := 64)

theorem disjointLo (x y n : Nat) (h : 2^n.log2 = n) (hy : y % n = 0) :
    (x % n) &&& y = 0 := by rw [packed _ _ _ h, hy, Nat.and_zero]

theorem disjointHi (x y n : Nat) (h : 2^n.log2 = n) (hy : y % n = 0) :
    y &&& (x % n) = 0 := by rw [Nat.and_comm, disjointLo _ _ _ h hy]

theorem orBound (x y m : Nat) (h : 2^m.log2 = m) (hx : x < m) (hy : y < m) :
    x ||| y < m := by
  rw [← h] at hx hy ⊢
  exact Nat.or_lt_two_pow hx hy

theorem maskedAnd (x y m : Nat) (h : 2^m.log2 = m) :
    (x &&& y) % m = (x % m) &&& (y % m) := by
  rw [← h, Nat.and_mod_two_pow]

theorem maskedOr (x y m : Nat) (h : 2^m.log2 = m) :
    (x ||| y) % m = (x % m) ||| (y % m) := by
  rw [← h, Nat.or_mod_two_pow]

theorem restoreStack (x y : X86.Val) : y + (x - y) = x := by
  rw [BitVec.add_comm, BitVec.sub_add_cancel]

macro "tv_simp" : tactic => `(tactic|
  (simp (config := { failIfUnchanged := false }) only [BitVec.reduceAdd, BitVec.ofNat_toNat, BitVec.setWidth_eq, Load.external_word]
   <;> simp (config := { failIfUnchanged := false }) only [restoreStack, ↓ signedSub, ↓ signedGe, ↓ lowSub, ↓ BitVec.sub_add_cancel, offsetBV, ↓ signExtension, readBack, pointerWord]
   <;> simp (config := { failIfUnchanged := false }) (disch := decide) only [subOffset, xorOnes]
   <;> simp (config := { failIfUnchanged := false }) only [↓ maskBound, arithmeticShift,
     X86.Mem.readSize, X86.Size.bytes, zeroTest, maskU, signBit, extend, signedOf, BitVec.toNat_signExtend,
     BitVec.toNat_setWidth, BitVec.msb_eq_decide, BitVec.toNat_neg, BitVec.toNat_sub, BitVec.toNat_not,
     restoreStack, BitVec.xor_self, BitVec.and_self, BitVec.zero_and, BitVec.zero_or, BitVec.add_zero,
     BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.zero_add, BitVec.mul_one, truncNat, BitVec.toNat_and, BitVec.toNat_or,
     BitVec.toNat_xor, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ushiftRight,
     BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, X86.Size.bits, Nat.mod_mod,
     Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.and_mod_two_pow, Nat.or_mod_two_pow,
     Nat.xor_mod_two_pow, Nat.mod_add_mod, Nat.add_mod_mod, Nat.mod_mul_mod,
     Nat.mul_mod_mod]
   <;> simp (config := { failIfUnchanged := false }) (disch := decide) only [Nat.mod_mod_of_dvd, Nat.mod_mod_of_dvd']
   <;> simp (config := { failIfUnchanged := false }) [Nat.and_comm, Nat.or_comm, truncNat, X86.Size.bits, Word]
   <;> simp (config := { failIfUnchanged := false }) (disch := decide) only [reduceOffset]
   <;> simp (config := { failIfUnchanged := false })))

theorem flagNat (p : Prop) [Decidable p] (m : Nat) (hm : 1 < m) :
    (if p then (1 : Nat) else 0) % m = if p then 1 else 0 := by
  split <;> simp [Nat.mod_eq_of_lt hm]

theorem flagWord (p : Prop) [Decidable p] (x y : X86.Val) :
    (if p then x else y).toNat = if p then x.toNat else y.toNat := by
  split <;> rfl

theorem inverseFlag (p : Prop) [Decidable p] (m : Nat) (hm : 1 < m) :
    (if p then (0 : Nat) else 1) % m = if ¬p then 1 else 0 := by
  by_cases h : p <;> simp [h, Nat.mod_eq_of_lt hm]

theorem flagAnd (p q : Prop) [Decidable p] [Decidable q] :
    ((if p then (1 : Nat) else 0) &&& (if q then 1 else 0) = 0) ↔ ¬(p ∧ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem lowDiff (x y : Nat) :
    (18446744073709551616 - y % 4294967296 + x) % 4294967296 =
      (4294967296 + x % 4294967296 - y % 4294967296) % 4294967296 := by omega

theorem readPrefix (m : X86.Mem) (a : X86.Val) (n r : Nat) (h : n ≤ r) :
    (m.readN a n).toNat % 2^(8*n) = (m.readN a r).toNat % 2^(8*n) := by
  suffices (m.readN a n).setWidth (8*n) = (m.readN a r).setWidth (8*n) by
    simpa only [BitVec.toNat_setWidth] using congrArg BitVec.toNat this
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  induction n generalizing a r i with
  | zero => omega
  | succ n ih =>
    cases r with
    | zero => omega
    | succ r =>
      rw [X86.Mem.readN, X86.Mem.readN, BitVec.getLsbD_or, BitVec.getLsbD_or,
        BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft]
      by_cases low : i < 8
      · simp [low]
      · rw [ih (a+1) r (by omega) (i-8) (by omega)]

theorem readWidth (m : X86.Mem) (a : X86.Val) (n k : Nat) (short : n < 8)
    (width : k ∣ 2^(8*n)) :
    (m.readN a n).toNat % k = (m.readN a 8).toNat % k := by
  rw [← Nat.mod_mod_of_dvd _ width, readPrefix m a n 8 (Nat.le_of_lt short), Nat.mod_mod_of_dvd _ width]

theorem invertBit (x : Nat) : 1 ^^^ (x % 2) = 1 - x % 2 := by
  rcases show x % 2 = 0 ∨ x % 2 = 1 by omega with h | h <;> rw [h] <;> decide

macro "tv_fields" : tactic => `(tactic|
  (tv_simp
   all_goals intros
   all_goals repeat' split
   all_goals tv_simp
   all_goals simp (config := { failIfUnchanged := false }) (disch := decide) only
     [flagWord, flagNat, inverseFlag, flagAnd, lowDiff, Nat.shiftRight_eq_div_pow, andMax, xorZero, andLow, Nat.mod_mod, Nat.mod_mod_of_dvd, Nat.mod_mod_of_dvd', xorMod,
      Nat.and_or_distrib_left, Nat.and_or_distrib_right, field, fieldRight, maskedAnd, maskedOr] at *
   all_goals simp (config := { failIfUnchanged := false })
     [wordMod, Nat.xor_comm, Nat.and_comm, Nat.or_comm, Nat.or_assoc] at *
   all_goals simp (config := { failIfUnchanged := false }) (disch := first | decide | omega) only
     [flagWord, flagNat, inverseFlag, flagAnd, lowDiff, field, fieldRight, disjointLo, disjointHi, Nat.mod_mod, Nat.mod_mod_of_dvd, Nat.mod_mod_of_dvd'] at *
   all_goals simp (config := { failIfUnchanged := false }) (disch := decide) only
     [readWidth, invertBit] at *
   all_goals first
     | contradiction
     | exact Nat.lt_of_le_of_lt (Nat.div_le_self ..) (Nat.mod_lt _ (by decide))
     | omega
     | (apply orBound <;> first | decide | omega)
     | (apply Nat.sub_eq_zero_of_le; apply Nat.le_of_eq; congr 1 <;> omega)
     | (simp_all [Nat.shiftRight_eq_div_pow] <;> omega)
     | (congr 1 <;> omega)
     | (repeat' split at *
        all_goals simp (config := { failIfUnchanged := false }) (disch := assumption) only [Nat.mod_eq_of_lt] at *
        all_goals omega)))

/-- Check each pair of feasible paths. Equality is a kernel obligation
on the original semantics, including any poison and width checks. -/
macro "tv_symbolic" : tactic => `(tactic|
  (intro cpu
   try intro rt
   tv_reduce
   all_goals first
     | (intros
        tv_simp
        all_goals repeat' split
        all_goals first
          | rfl
          | (change (_ : X86.Val) = _; exact restoreStack ..)
          | (simp_all [Word, Load.external, ptrOf, lowSub, zeroTest, truncNat, X86.Size.bits, maskU, mask,
                BitVec.and_self, Nat.and_comm, Nat.or_comm] <;>
               first | omega | exact Nat.lt_of_le_of_lt Nat.and_le_left (by decide))
          | (first
              | (rw [show _ % 2^64 = _ from Nat.mod_eq_of_lt _])
              | (rw [← (Load.external_eq_iff ..).mpr])
              | (rw [(Load.external_eq_iff ..).mp])
              | (rw [Load.external_eq_iff]))
            <;> (simp_all [Word, Load.external, ptrOf, lowSub, zeroTest, truncNat, X86.Size.bits, maskU, mask,
                BitVec.and_self, Nat.and_comm, Nat.or_comm] <;>
               first | omega | exact Nat.lt_of_le_of_lt Nat.and_le_left (by decide) | rfl)
          | omega)
     | tv_fields))
end Symbolic

theorem transfer_readonly {w n v guardAt s u} (proof : Transferred w n v guardAt s u)
    {t} (reach : Reachable machine s t) : same s t :=
  (proof.2.2.1.reachPost t reach).1

theorem transfer_step_bound {w n v guardAt s u} (proof : Transferred w n v guardAt s u) :
    (∀ tr t, Steps machine s tr t → tr.length ≤ n) ∧
    ∃ z, Steps machine s (List.replicate n .tau) z ∧ widths z = [] ∧
      returned ((arch s).isa.regs.get .rsp) (target (arch s)) z :=
  ⟨fun tr t path => (proof.2.2.1.traceOk tr t path).1, proof.2.2.2⟩

end Solver.Certificate.Translation
