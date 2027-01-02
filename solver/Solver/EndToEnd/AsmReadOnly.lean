import Solver.Flow.AsmReadOnly
import Solver.EndToEnd.LinkedInline
import Solver.Isa.Dispatch

/-! Write exclusion across inline assembly that only reads.

`ReadOnly.VerifiedReturning` rejects inline assembly, whose effects belong to the
calling function. Here a recognized read template may occur. An implementation
must bind each such return to the execution of one of the instructions the
template encodes; `Isa.ReadTemplate.frame` then shows that the return preserves
memory. -/
namespace Solver.EndToEnd.ReadOnly
open Solver.EndToEnd.SSA
open Solver.Core Solver.Machine Klean.Llvm Klean.Llvm.Effect
open Klean.Llvm.Effect.Hardware

variable {p : Platform} {d : DeviceSpec} {b : Binding} {c : CpuId}


open Solver.Isa

def readTemplate (a : Call) : Option (List ReadTemplate.Kind) :=
  match a.callee with
  | .asm text _ => ReadTemplate.kind text
  | _ => none

def acceptsTemplates (st : Stmt) : Bool :=
  acceptsReturning st ||
    match st.body with
    | .call c => (readTemplate c).isSome
    | _ => false

def templateBlockOK (b : Block) : Bool := localTerm b.term && b.body.all acceptsTemplates

def checkTemplates (f : Fn) : Bool :=
  (f.blocks.find? (fun b => b.label == "entry")).isSome && f.blocks.all templateBlockOK

private theorem acceptedTemplates {st : Stmt} (h : acceptsTemplates st = true) :
    writesNothing st = true := by
  cases eq : st.body <;> simp_all [acceptsTemplates, acceptsReturning, accepts, writesNothing]

/-- The selected CPU is about to execute a recognized template. -/
def Pending (c : CpuId) (s : System p d) (ks : List ReadTemplate.Kind) : Prop :=
  ∃ f name a rest, (s.cpus c).control = .running f ∧ f.block.body = ⟨name, .call a⟩ :: rest ∧
    readTemplate a = some ks


/-- The returning machine with memory-preserving template returns. -/
def templated (p : Platform) (d : DeviceSpec) (b : Binding) (c : CpuId) :
    MachineSemantics (Dispatch.Target p d) :=
  ⟨fun s l t => (Dispatch.returning p d b c).step s l t ∧
    ∀ ks, Pending c s ks → Dispatch.CallReturn c s l t → Preserves s t⟩

/-- Assembly and decoding correspondence: each template return executes one of
the template's encodings. It states no property of that instruction. -/
def templateBinding (commit : Commit p d) (M : MachineSemantics (Dispatch.Target p d))
    (b : Binding) (c : CpuId) : Assumption :=
  ⟨"read template binding", .binaryBinding,
    ∀ s l t, M.step s l t → (Dispatch.returning p d b c).step s l t ∧
      ∀ ks, Pending c s ks → Dispatch.CallReturn c s l t →
        ∃ is, ReadTemplate.EncodesList ks is ∧ ExecutesList commit is s t⟩

theorem binding_refines {commit : Commit p d} {M : MachineSemantics (Dispatch.Target p d)}
    (bound : (templateBinding commit M b c).proposition) {s t : System p d} {l : Label}
    (step : M.step s l t) : (templated p d b c).step s l t := by
  obtain ⟨run, reads⟩ := bound s l t step
  refine ⟨run, fun ks pending returned => ?_⟩
  obtain ⟨_, encoded, executed⟩ := reads ks pending returned
  exact executed.preserves encoded

/-- Witness executions for `Commit.none` from any memory-preserving pair. -/
theorem executesList_witness {ks : List ReadTemplate.Kind} {s t : System p d}
    (h : Preserves s t) :
    ExecutesList Commit.none (ks.map ReadTemplate.witness) s t := by
  induction ks generalizing s t with
  | nil => exact h
  | cons k ks ih => exact ⟨s, ⟨{}, ⟨rfl, rfl⟩⟩, ih h⟩

/-- The binding premise is satisfiable on every platform. -/
theorem templated_binds :
    (templateBinding Commit.none (templated p d b c) b c).proposition := by
  intro s l t step
  refine ⟨step.1, fun ks pending returned => ?_⟩
  refine ⟨ks.map ReadTemplate.witness, ReadTemplate.EncodesList_witness ks, ?_⟩
  exact executesList_witness (step.2 ks pending returned)

def templateContract (M : MachineSemantics (Dispatch.Target p d)) (b : Binding) (c : CpuId) :
    Contract (Dispatch.Target p d) where
  pre s := valid acceptsTemplates (s.cpus c).control
  post s :=
    (∀ l t, Step (DMA.platform p d) (Hardware.resolve b s c) (Handle p d b) c s l t →
      t.memory = s.memory ∧ t.memorySys = s.memorySys ∧ readLabel l) ∧
    ∀ ks l t, Pending c s ks → M.step s l t → Dispatch.CallReturn c s l t → Preserves s t
  rely _ _ := True
  guarantee s t := valid acceptsTemplates (s.cpus c).control →
    valid acceptsTemplates (t.cpus c).control
  traceSafe _ := True

/-- Own hardware steps and own template returns preserve memory on every
bound implementation. Callee writes remain excluded from the claim. -/
def VerifiedTemplates (f : Fn) : Prop :=
  ∀ (p : Platform) (d : DeviceSpec) (b : Binding) (c : CpuId)
    (s : System p d) (args : List Word) (r : Rt),
    ∃ x, enter f args r = some x ∧
      ∀ (commit : Commit p d) (M : MachineSemantics (Dispatch.Target p d)),
        AllAssumptionsHold [templateBinding commit M b c] →
          ContractSatisfied M (setControl (p := DMA.platform p d) s c x) (templateContract M b c)

private theorem templateKeeps {u v : System p d} {label : Label}
    (step : (Dispatch.returning p d b c).step u label v)
    (inv : valid acceptsTemplates (u.cpus c).control) :
    valid acceptsTemplates (v.cpus c).control := by
  rcases step with hw | ret
  · rcases frame hw c with same | run
    · rwa [same]
    · exact (cpu run (fun _ => acceptedTemplates) inv).1
  · cases ret with
    | resume w f name a rest t pc body external keeps =>
      rw [pc] at inv
      obtain ⟨all, here⟩ := inv
      rw [body, List.all_cons] at here
      simp only [setControl, ↓reduceIte]
      refine ⟨all, ?_⟩
      simp_all

theorem verifiedTemplates {f : Fn} (ok : checkTemplates f = true) : VerifiedTemplates f := by
  intro p d b c s args r
  obtain ⟨existsEntry, blocks⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨blk, found⟩ := Option.isSome_iff_exists.mp existsEntry
  let x := Control.running ⟨f, blk, entryState f args r⟩
  have start : valid acceptsTemplates x :=
    ⟨blocks, List.all_eq_true.mp blocks blk (List.mem_of_find?_eq_some found)⟩
  refine ⟨x, by simp [enter, found, x], fun commit M ledger => ?_⟩
  let init := setControl (p := DMA.platform p d) s c x
  have initial : valid acceptsTemplates (init.cpus c).control := by
    simpa [init, setControl] using start
  refine ⟨initial, ?_, ?_, fun _ _ _ => trivial⟩
  · intro a l t _ step inv
    exact templateKeeps (binding_refines ledger.1 step).1 inv
  · intro a hr
    have inv := Reachable.invariant_induction (M := M) (init := init)
      (Inv := fun u => valid acceptsTemplates (u.cpus c).control) initial
      (fun _ _ _ h edge => templateKeeps (binding_refines ledger.1 edge).1 h) a hr
    exact ⟨fun l t step => (cpu step (fun _ => acceptedTemplates) inv).2,
      fun ks l t pending step returned => (binding_refines ledger.1 step).2 ks pending returned⟩

end Solver.EndToEnd.ReadOnly

/-! Resolve the instruction binding for a single read at a linked cutpoint.
All equivalent keys must match the decoded allocation. No correspondence
between source order and PC order is assumed. -/
namespace Solver.EndToEnd.LinkedReadTemplate
open Solver.Core Solver.Binary Solver.Binary.Artifact Solver.Machine.Image
open Solver.Machine.Arch.X86 Solver.Certificate.LinkedArray _root_.X86
open Solver.Isa.ReadTemplate

inductive Allocation where
  | scan (op : BitCntKind) (sz : Size) (dst src : GPR)
  | bt (ea : Ea) (src : GPR)
  | lea (dst : GPR)

def classify : _root_.X86.Op → Option Allocation
  | .bitcnt op sz dst (.reg src false) => some (.scan op sz dst src)
  | .bit .bt .q (.mem ea) (.reg src false) => some (.bt ea src)
  | .lea .q dst _ => some (.lea dst)
  | _ => none

def Allocation.op : Allocation → _root_.X86.Op
  | .scan op sz dst src => .bitcnt op sz dst (.reg src)
  | .bt ea src => .bit .bt .q (.mem ea) (.reg src)
  | .lea dst => .lea .q dst { ripRel := true }

def Allocation.kind : Allocation → Kind
  | .scan .. => .scan
  | .bt .. => .bt
  | .lea .. => .lea

theorem Allocation.encodes (a : Allocation) (len : Nat) : Encodes a.kind ⟨a.op, len⟩ := by
  cases a
  · exact ⟨_, _, _, _, _, rfl⟩
  · exact ⟨_, _, _, _, rfl⟩
  · exact ⟨_, _, _, _, rfl⟩

private def scanName : BitCntKind → Option String
  | .bsr => some "bsr"
  | .bsf => some "bsf"
  | .tzcnt => some "tzcnt"
  | .lzcnt => some "lzcnt"
  | .popcnt => some "popcnt"
  | _ => none

def Allocation.accepts (a : Allocation) (s : EnvSpec.Asm.Site) : Bool :=
  let cc := ["dirflag", "fpsr", "flags"]
  let tail := ",~{dirflag},~{fpsr},~{flags}"
  "x86_64-".toList.isPrefixOf s.triple.toList && !s.callbr && s.successors.isEmpty && s.result.isSome &&
  Solver.Isa.ReadTemplate.kind s.text == some [a.kind] &&
  match a with
  | .scan op sz dst src =>
    let ty := "i" ++ toString sz.bits
    dst != .rsp && src != .rsp && sz != .b && s.flags.isEmpty && s.clobbers == cc &&
    match scanName op, s.operands with
    | some m, [input] =>
      (ty ++ " ").toList.isPrefixOf input.toList && s.signature == ty && s.constraints == "=r,r" ++ tail &&
      (s.text == m ++ " $1,$0" || s.text == m ++ LinkedInline.suffix sz ++ " $1,$0")
    | some m, [input, tied] =>
      let narrow := sz == .q && s.signature == "i32"
      (ty ++ " ").toList.isPrefixOf input.toList && (s.signature ++ " ").toList.isPrefixOf tied.toList &&
      (narrow || s.signature == ty) && s.constraints == "=r,r,0" ++ tail &&
      s.text == m ++ LinkedInline.suffix sz ++ (if narrow then " $1,${0:q}" else " $1,$0")
    | _, _ => false
  | .bt ea src =>
    src != .rsp && ea.seg.isNone && s.flags == ["sideeffect"] && s.signature == "i8" &&
    s.clobbers == "memory" :: cc && s.constraints == "={@ccc},*m,Ir,~{memory}" ++ tail &&
    words s.text.toList == ["btq".toList, "$2".toList, "$1".toList] &&
    match s.operands with
    | [base, index] => "ptr ".toList.isPrefixOf base.toList && "i64 ".toList.isPrefixOf index.toList
    | _ => false
  | .lea dst =>
    dst != .rsp && s.flags.isEmpty && s.clobbers == cc && s.operands.isEmpty &&
    s.signature == "i64" && s.constraints == "=r" ++ tail && s.text == "lea 0(%rip), $0"

structure Binding where
  keys : List EnvSpec.Asm.Key
  fn : Symbol
  code : Slice

def Binding.matches (x : Binding) (a : Allocation) : Bool :=
  !x.keys.isEmpty && x.keys.all fun k =>
    x.fn.name == k.function.toUTF8.data.toList && a.accepts k.site

def inspect (f : File) (r : Mapping) (x : Binding) : Bool :=
  x.fn.matches f true &&
  decide (x.fn.addr ≤ x.code.pc ∧ x.code.pc + x.code.bytes.length ≤ x.fn.addr + x.fn.size ∧
    r.base ≤ x.code.pc ∧ x.code.pc + x.code.bytes.length ≤ r.base + r.len) &&
  f.slice (r.off + (x.code.pc - r.base)) x.code.bytes.length == x.code.bytes &&
  (decodeAs classify Allocation.op x.code.bytes).any x.matches

def Closed (f : File) (img : Image) (x : Binding) : Prop :=
  parse f.bytes false = some img ∧ x.fn.matches f true = true ∧
  x.fn.addr ≤ x.code.pc ∧ x.code.pc + x.code.bytes.length ≤ x.fn.addr + x.fn.size ∧
  ∃ a : Allocation, x.matches a = true ∧
    let op : Instr := ⟨a.op, x.code.bytes.length⟩
    ∀ prior, let m := load img prior
      fetch m x.code.pc x.code.bytes.length = x.code.bytes ∧
      decode (fetch m x.code.pc x.code.bytes.length) = some (.user op) ∧
      (∀ c, (X86.step op c).mem = c.mem) ∧
      ∀ (p : Platform) (s : MachineState (platform p)) (i : CpuId),
        let u : State := (s.cpus i).arch
        s.memory = m → u.isa.rip.toNat = x.code.pc → u.isa.stopped = false →
        ∃ t, (machine p (fromBytes [x.code])).step s .tau t ∧
          ∀ k ∈ x.keys, a.accepts k.site = true ∧
            Solver.Isa.x86Rule (p := p) k.site (X86.step op) i (s.cpus i)
              (Solver.Isa.marker k.site i) (t.cpus i)

theorem replay {f : File} {img : Image} {r : Mapping} {x : Binding}
    (parsed : parse f.bytes false = some img) (valid : r.ok f)
    (mem : r.segment f ∈ img.segments) (ok : inspect f r x = true) :
    Closed f img x := by
  simp only [inspect, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  obtain ⟨⟨⟨fn, start, stop, lo, hi⟩, raw⟩, accepted⟩ := ok
  cases eq : decodeAs classify Allocation.op x.code.bytes with
  | none => simp [eq] at accepted
  | some a =>
    have shape : x.matches a = true := by simpa [eq] using accepted
    have dec := (decodeAs_exact eq).1
    refine ⟨parsed, fn, start, stop, a, shape, ?_⟩
    intro op prior m
    have got := (fetch_slice valid mem (load_loaded (parse_check parsed) prior) lo hi).trans raw
    refine ⟨got, got.symm ▸ dec, frame (a.encodes _), ?_⟩
    intro p s i u store rip live
    let t := replaceCpu s i { s.cpus i with arch := retire u (X86.step op u.isa) }
    refine ⟨t, ⟨i, .user op, ⟨x.code, by simp, rip.symm, ?_⟩, ⟨live, by simp⟩, rfl, rfl⟩, ?_⟩
    · rw [store, got]; exact dec
    · intro k hk
      simp only [Binding.matches, Bool.and_eq_true, List.all_eq_true] at shape
      exact ⟨(shape.2 k hk).2, live, rfl, by simp [t, replaceCpu, u]⟩

theorem replayAll {f : File} {img : Image} {r : Mapping} {xs : List Binding}
    (parsed : parse f.bytes false = some img) (valid : r.ok f)
    (mem : r.segment f ∈ img.segments) (ok : xs.all (inspect f r) = true) :
    ∀ x ∈ xs, Closed f img x :=
  fun _ h => replay parsed valid mem (List.all_eq_true.mp ok _ h)

end Solver.EndToEnd.LinkedReadTemplate

/-! An empty template has no distinguished instruction address. Prove its
effect at *every* cut in the symbol, including a cut after its last byte.
The receipt uses the entry as a witness, never as an inferred source PC. -/
namespace Solver.EndToEnd.LinkedBarrier
open Solver.Core Solver.Binary Solver.Binary.Artifact Solver.Machine.Image
open Solver.Isa.Dispatch.Occurrence

abbrev Binding := LinkedReadTemplate.Binding

def accepts (fn : Solver.Certificate.LinkedArray.Symbol) (k : EnvSpec.Asm.Key) : Bool :=
  fn.name == k.function.toUTF8.data.toList && "x86_64-".toList.isPrefixOf k.site.triple.toList &&
    k.site.isBarrier

def inspect (f : File) (r : Mapping) (x : Binding) : Bool :=
  x.fn.matches f true && !x.keys.isEmpty && x.keys.all (accepts x.fn) &&
  x.code.bytes.isEmpty && x.code.pc == x.fn.addr &&
  decide (r.base ≤ x.fn.addr ∧ x.fn.addr + x.fn.size ≤ r.base + r.len)

def Closed (f : File) (img : Image) (x : Binding) : Prop :=
  parse f.bytes false = some img ∧ x.fn.matches f true = true ∧
  x.code.bytes = [] ∧ x.code.pc = x.fn.addr ∧
  (∃ r : Mapping, r.ok f ∧ r.segment f ∈ img.segments ∧
    r.base ≤ x.fn.addr ∧ x.fn.addr + x.fn.size ≤ r.base + r.len) ∧
  ∀ k ∈ x.keys, accepts x.fn k = true ∧
    SSA.external { callee := .asm k.site.text true, args := [], ret := none } = true ∧
    ∀ (p : Platform) (hw : MachineSemantics p), BarrierCertificate k hw ∧
      ∀ pc, x.fn.addr ≤ pc → pc ≤ x.fn.addr + x.fn.size →
        (∀ prior, fetch (load img prior) pc x.code.bytes.length = x.code.bytes) ∧
        ∀ (s : MachineState p) (i : CpuId), Steps hw s [] s ∧
          (CpuRule.machine (Solver.Isa.barrier k.site)).step s (.vis (.fence i .compilerBarrier)) s ∧
          ∀ t, Steps hw s [] t → t = s

theorem replay {f : File} {img : Image} {r : Mapping} {x : Binding}
    (parsed : parse f.bytes false = some img) (valid : r.ok f)
    (mem : r.segment f ∈ img.segments) (ok : inspect f r x = true) :
    Closed f img x := by
  simp only [inspect, Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff,
    beq_iff_eq, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨fn, _⟩, all⟩, empty⟩, entry⟩, range⟩ := ok
  refine ⟨parsed, fn, empty, entry, ⟨r, valid, mem, range⟩, ?_⟩
  intro k hk
  have shape := (Bool.and_eq_true_iff.mp (all k hk)).2
  refine ⟨all k hk, ?_, fun _ hw => ⟨barrierReplay _ shape hw, ?_⟩⟩
  · simp only [EnvSpec.Asm.Site.isBarrier, Bool.and_eq_true] at shape
    simp only [SSA.external]
    grind
  · intro pc _ _
    refine ⟨by simp [empty, fetch], fun s i => ⟨.refl _, Solver.Isa.barrier_step _ _ s shape, ?_⟩⟩
    intro t steps
    cases steps
    rfl

theorem replayAll {f : File} {img : Image} {r : Mapping} {xs : List Binding}
    (parsed : parse f.bytes false = some img) (valid : r.ok f)
    (mem : r.segment f ∈ img.segments) (ok : xs.all (inspect f r) = true) :
    ∀ x ∈ xs, Closed f img x :=
  fun _ h => replay parsed valid mem (List.all_eq_true.mp ok _ h)

end Solver.EndToEnd.LinkedBarrier
