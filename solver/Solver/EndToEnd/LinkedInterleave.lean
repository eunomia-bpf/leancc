import Solver.Core.Progress
import Solver.Iris.Adequacy
import Solver.Certificate.LinkedGraph
import Solver.Certificate.LinkedBlock
import Solver.Certificate.LinkedPointer

/-! Linked ranges under interference. Between any two instructions of the
selected CPU, the rest of the machine may change data memory and registers
arbitrarily, provided the instruction pointer, liveness and the bytes still
to be executed survive. No selected step then writes memory. -/
namespace Solver.EndToEnd.LinkedBlock
open Solver.Binary.LinkedCfg Solver.Core Solver.Isa.Jit X86
open Solver.Isa.Jit.Expansion.X64 (fetch)

variable {p : Platform}

/-- What interference must preserve. Nothing else is constrained, apart
from coherence of the shared memory with the ISA view. -/
structure Keeps (i : CpuId) (s t : State p) : Prop where
  pc : (cpu t i).rip = (cpu s i).rip
  live : (cpu s i).stopped = false → (cpu t i).stopped = false
  control : code t i = code s i
  text : fetch (cpu t i).mem (cpu s i).rip (code s i).flatten.length =
    fetch (cpu s i).mem (cpu s i).rip (code s i).flatten.length
  coherent : t.memory = mirror (cpu t i).mem

def shared (p : Platform) (i : CpuId) := mix (machine p i true) (Keeps i)

theorem Good.keeps {s t : State p} {i : CpuId} (ok : Good s i) (k : Keeps i s t) :
    Good t i := by
  obtain ⟨_, ck, ready⟩ := ok
  refine ⟨k.coherent, k.control ▸ ck, fun more => ?_⟩
  rw [k.control] at more ⊢
  obtain ⟨live, bytes⟩ := ready more
  exact ⟨k.live live, by rw [k.pc, k.text, bytes]⟩

theorem Good.shared {s u : State p} {i : CpuId} (ok : Good s i)
    (reach : Reachable (shared p i) s u) : Good u i := by
  obtain ⟨_, path⟩ := reach
  exact (((rule p i).rely (R := Keeps i) (fun _ _ h => h.keeps)).replay ok path).2

/-- Every interleaved state satisfies the sequential contract again. An
unfinished range can also still step, and that step preserves memory. -/
def Interleaved (pc : Nat) (xs : Block) : Prop :=
  ∀ (p : Platform) (s : State p) (i : CpuId) (u : State p),
    Reachable (shared p i) (entry s i pc xs) u →
    ContractSatisfied (machine p i true) u (contract p i) ∧
    (code u i ≠ [] → ∃ t, (machine p i true).step u .tau t)

theorem Closed.interleaved {pc : Nat} {xs : Block} (closed : Closed pc xs) :
    Interleaved pc xs := by
  intro p s i u reach
  have good := Good.shared (closed p s i).1.initPre reach
  refine ⟨verified good, fun more => ?_⟩
  obtain ⟨t, det, _⟩ := advance good more
  exact ⟨t, (det _ _).mpr ⟨rfl, rfl⟩⟩

/-- Every linked replay receipt already carries the interleaved property. -/
theorem Receipt.interleaved {pc : Nat} {raw : List UInt8} {xs : Block}
    (r : Receipt pc raw xs) : Interleaved pc xs :=
  r.closed.interleaved

/-- The interference premise admits a byte store by another agent to any
address outside the bytes still to be executed. -/
theorem keeps_poke (s : State p) (i : CpuId) (a : Val) (b : BitVec 8)
    (apart : ∀ j < (code s i).flatten.length, (cpu s i).rip + BitVec.ofNat 64 j ≠ a) :
    Keeps i s (install s i { cpu s i with mem := (cpu s i).mem.write a b } (code s i)) := by
  refine ⟨by simp, fun h => by simpa [Cpu.stopped] using h, by simp, ?_, by simp only [cpu_install]; rfl⟩
  · rw [cpu_install]
    apply List.map_congr_left
    intro j hj
    exact Mem.read_write_ne _ _ _ _ (apart j (List.mem_range.mp hj))

/-! ### Counting the selected steps

Both kinds of transition carry the same trace label, so a trace alone cannot
say who moved. `Mixed s n u` records the choice: `n` counts only the steps of
the selected CPU. It says nothing about how often that CPU is scheduled, or
about the number of outside steps. -/

inductive Mixed (p : Platform) (i : CpuId) : State p → Nat → State p → Prop where
  | refl (s : State p) : Mixed p i s 0 s
  | selected {s t u : State p} {l : Label} {n : Nat} :
      (machine p i true).step s l t → Mixed p i t n u → Mixed p i s (n+1) u
  | external {s t u : State p} {n : Nat} :
      Keeps i s t → Mixed p i t n u → Mixed p i s n u

/-- Every finite trace under interference has such a count. -/
theorem Mixed.of_steps {s u : State p} {i : CpuId} {tr : Trace}
    (path : Steps (shared p i) s tr u) : ∃ n, Mixed p i s n u := by
  induction path with
  | refl => exact ⟨0, .refl _⟩
  | step first _ ih =>
    obtain ⟨n, rest⟩ := ih
    rcases first with own | other
    · exact ⟨n+1, .selected own rest⟩
    · exact ⟨n, .external other rest⟩

/-- A counted execution is an execution under interference. -/
theorem Mixed.steps {s u : State p} {i : CpuId} {n : Nat} (path : Mixed p i s n u) :
    ∃ tr, Steps (shared p i) s tr u := by
  induction path with
  | refl => exact ⟨[], .refl _⟩
  | selected own _ ih => exact ih.elim fun _ rest => ⟨_, .step (.inl own) rest⟩
  | external other _ ih => exact ih.elim fun _ rest => ⟨_, .step (l := .tau) (.inr other) rest⟩

/-- Selected steps consume the partition; outside steps leave it unchanged. -/
theorem Good.mixed {s u : State p} {i : CpuId} {n : Nat} (ok : Good s i)
    (path : Mixed p i s n u) : Good u i ∧ n + (code u i).length = (code s i).length := by
  induction path with
  | refl => exact ⟨ok, Nat.zero_add _⟩
  | selected own _ ih =>
    obtain ⟨next, _, _, cost⟩ := consumption ok own
    obtain ⟨good, count⟩ := ih next
    exact ⟨good, by rw [Nat.succ_add, count]; exact cost⟩
  | external other _ ih =>
    obtain ⟨good, count⟩ := ih (ok.keeps other)
    exact ⟨good, other.control ▸ count⟩

/-- At most `xs.length` selected steps occur from the entry, however many
outside steps intervene. Below that count the selected CPU can still step. At
that count it cannot, even after further interference. -/
def SelectedBounded (pc : Nat) (xs : Block) : Prop :=
  ∀ (p : Platform) (s : State p) (i : CpuId) (n : Nat) (u : State p),
    Mixed p i (entry s i pc xs) n u →
    n ≤ xs.length ∧
    (n < xs.length → ∃ t, (machine p i true).step u .tau t) ∧
    (n = xs.length → ∀ l t, ¬ (machine p i true).step u l t)

theorem Closed.selectedBounded {pc : Nat} {xs : Block} (closed : Closed pc xs) :
    SelectedBounded pc xs := by
  intro p s i n u path
  obtain ⟨good, count⟩ := Good.mixed (closed p s i).1.initPre path
  exact good.finish (by simpa only [entry, code_install] using count)

theorem Receipt.selectedBounded {pc : Nat} {raw : List UInt8} {xs : Block}
    (r : Receipt pc raw xs) : SelectedBounded pc xs :=
  r.closed.selectedBounded

end Solver.EndToEnd.LinkedBlock

namespace Solver.EndToEnd.LinkedGraph
open Solver.Binary.LinkedCfg Solver.Core Solver.Binary.Artifact Solver.Machine.Image X86
open LinkedBlock (Block State cpu code mirror install platform cpu_install)
open Solver.Isa.Jit.Expansion.X64 (fetch)

variable {p : Platform} {i : CpuId} {g : Table}

/-- A back edge can revisit any instruction. Preserve every fetch window,
even when a step changes the data read by the next instruction or its flags. -/
structure Keeps (g : Table) (i : CpuId) (s t : State p) : Prop where
  pc : (cpu t i).rip = (cpu s i).rip
  live : (cpu s i).stopped = false → (cpu t i).stopped = false
  control : code t i = code s i
  text : ∀ a b, (a, b) ∈ g →
    fetch (cpu t i).mem a b.length = fetch (cpu s i).mem a b.length
  coherent : t.memory = mirror (cpu t i).mem

theorem keeps_poke (g : Table) (s : State p) (i : CpuId) (a : Val) (b : BitVec 8)
    (apart : ∀ pc bs, (pc, bs) ∈ g → ∀ j < bs.length, pc + BitVec.ofNat 64 j ≠ a) :
    Keeps g i s (install s i { cpu s i with mem := (cpu s i).mem.write a b } (code s i)) := by
  refine ⟨by simp, fun h => by simpa [Cpu.stopped] using h, by simp, ?_, by simp only [cpu_install]; rfl⟩
  · intro pc bs mem
    rw [LinkedBlock.cpu_install]
    apply List.map_congr_left
    intro j hj
    exact Mem.read_write_ne _ _ _ _ (apart pc bs mem j (List.mem_range.mp hj))

theorem Good.keeps {s t : State p} (ok : Good g s i) (k : Keeps g i s t) : Good g t i := by
  obtain ⟨_, ck, bytes, ready⟩ := ok
  refine ⟨k.coherent, ck, fun a b h => (k.text a b h).trans (bytes a b h), fun more => ?_⟩
  rw [k.control] at more
  exact ⟨k.live (ready more).1, by rw [k.pc]; exact (ready more).2⟩

def shared (p : Platform) (i : CpuId) (g : Table) (concrete : Bool) :=
  mix (machine p i g concrete) (Keeps g i)

def sharedSimulation (p : Platform) (i : CpuId) (g : Table) :=
  ((rule p i g).rely (R := Keeps g i) (fun _ _ h => h.keeps)).simulation

/-- The guarantee applies to the selected CPU, never to outside stores.
Every finite mixed trace lifts to the graph with the same final state. -/
def Interleaved (g : Table) (s : State p) (i : CpuId) : Prop :=
  ∀ tr t, Steps (shared p i g true) s tr t →
    Steps (shared p i g false) s (mapTrace some tr) t ∧
    ContractSatisfied (machine p i g true) t (contract p i g) ∧
    (code t i ≠ [] → ∃ u, (machine p i g true).step t .tau u)

theorem Good.interleaved {s : State p} (ok : Good g s i) : Interleaved g s i := by
  intro tr t path
  obtain ⟨graph, good⟩ := ((rule p i g).rely (R := Keeps g i) (fun _ _ h => h.keeps)).replay ok path
  exact ⟨graph, verified good, progress good⟩

/-- Start with the loaded virtual image, including data and stack aliases.
No proposed instruction bytes are copied into the initial store. -/
def InterleavedReceipt (f : File) (table slot pc n : Nat) (xs : Block) : Prop :=
  f.function table slot pc n = true ∧ xs.flatten.length = n ∧ xs ≠ [] ∧
  ∃ img, parse f.bytes false = some img ∧ ∀ prior,
    let m := LinkedPointer.store img prior
    Loaded img (mirror m) ∧ ∀ (p : Platform) (s : State p) (i : CpuId),
      Interleaved (layout (BitVec.ofNat 64 pc) xs)
        (install s i { cpu s i with mem := m, rip := BitVec.ofNat 64 pc, ms := none } xs) i

theorem replayInterleaved {f : File} {img : Image} {r : Mapping} {table slot pc n : Nat}
    {xs : Block} (parsed : parse f.bytes false = some img)
    (valid : r.ok f) (mem : r.segment f ∈ img.segments)
    (sym : f.function table slot pc n = true)
    (extent : r.base ≤ pc ∧ pc+n ≤ r.base+r.len ∧ xs.flatten.length = n)
    (slice : (f.slice (r.off + (pc-r.base)) n).map UInt8.toBitVec = xs.flatten)
    (ok : accept pc xs = true) : InterleavedReceipt f table slot pc n xs := by
  obtain ⟨lo, hi, len⟩ := extent
  have ne : xs ≠ [] := by intro h; simp [accept, h] at ok
  refine ⟨sym, len, ne, img, parsed, fun prior => ?_⟩
  have loaded := LinkedPointer.store_loaded (parse_check parsed) prior
  refine ⟨loaded, fun p s i => Good.interleaved ?_⟩
  apply good_install s i _ ok
  rw [LinkedPointer.fetch_mirror, len, fetch_slice valid mem loaded lo hi, slice]

end Solver.EndToEnd.LinkedGraph

/-! ### Fair exit through a loaded pointer slot

The slot is read once, by the transfer that establishes the entry state.
It must hold the destination at that cut only: later interference may rewrite
it, like any other data outside the instruction windows. Progress needs weak
fairness of the selected CPU after entry. -/
namespace Solver.EndToEnd.LinkedGraph
open Solver.Core Solver.Machine.Image X86
open LinkedBlock (Block State cpu code mirror)
open Solver.Isa.Jit.Expansion.X64 (fetch)

variable {p : Platform} {i : CpuId} {g : Table}

/-- The transitions of the selected CPU, as one fair action. -/
def selected (p : Platform) (i : CpuId) (g : Table) : StepSet (LinkedBlock.platform p) :=
  fun s l t => (machine p i g true).step s l t

/-- A selected transfer which leaves the checked range. -/
def exits (p : Platform) (i : CpuId) (g : Table) : StepSet (LinkedBlock.platform p) :=
  fun s l t => (machine p i g true).step s l t ∧ code t i = []

/-- In a forward graph, every weakly fair run from a checked state takes the
exiting transfer, whatever the interference does to data and registers. -/
theorem Good.fairExit {s : State p} (ok : Good g s i) (up : forwardTable g = true)
    (more : code s i ≠ []) (r : Run (shared p i g true)) (init : r.state 0 = s)
    (fair : r.WeaklyFair (selected p i g)) : ∃ n, r.Takes (exits p i g) n := by
  obtain ⟨n, _, taken⟩ := r.eventually_takes Nat.lt_wfRel.wf (ι := Unit)
    (fun _ => selected p i g) (fun _ => ()) (fun _ => fair)
    (fun k u => Good g u i ∧ code u i ≠ [] ∧ remaining g u i = k) (exits p i g)
    (fun _ u _ held => by
      obtain ⟨v, step⟩ := progress held.1 held.2.1
      exact ⟨.tau, v, .inl step, step⟩)
    (fun k u l v _ held step => by
      obtain ⟨good, alive, rank⟩ := held
      by_cases own : (machine p i g true).step u l v
      · by_cases done : code v i = []
        · exact .inl ⟨own, done⟩
        · exact .inr (.inl ⟨_, rank ▸ remaining_step good up own,
            (advance good own).1, done, rfl⟩)
      · have env : Keeps g i u v := step.resolve_left own
        refine .inr (.inr ⟨⟨good.keeps env, env.control ▸ alive, ?_⟩, own⟩)
        rw [← rank]
        simp only [remaining, env.control, env.pc])
    (n := 0) (k := remaining g s i) (by rw [init]; exact ⟨ok, more, rfl⟩)
  exact ⟨n, taken⟩

/-- The fairness premise is satisfiable from every state. -/
theorem fair_run (p : Platform) (i : CpuId) (g : Table) (s : State p) :
    ∃ r : Run (shared p i g true), r.state 0 = s ∧ r.WeaklyFair (selected p i g) := by
  classical
  let next (u : State p) : State p :=
    if h : ∃ v, (machine p i g true).step u .tau v then Classical.choose h else u
  let state (n : Nat) : State p := Nat.rec s (fun _ u => next u) n
  have own : ∀ u, (∃ v, (machine p i g true).step u .tau v) →
      (machine p i g true).step u .tau (next u) := fun u h => by
    simp only [next, dite_eq_left h]
    exact Classical.choose_spec h
  refine ⟨⟨state, fun _ => .tau, fun n => ?_⟩, rfl, fun n enabled => ?_⟩
  · by_cases h : ∃ v, (machine p i g true).step (state n) .tau v
    · exact .inl (.inl (own _ h))
    · exact .inr ⟨rfl, dite_eq_right h⟩
  · obtain ⟨l, v, _, step⟩ := enabled n (Nat.le_refl _)
    obtain rfl : l = .tau := step.1
    have taken := own _ ⟨v, step⟩
    exact ⟨n, Nat.le_refl _, .inl taken, taken⟩

end Solver.EndToEnd.LinkedGraph

namespace Solver.EndToEnd.LinkedPointer
open Solver.Core Solver.Binary.Artifact Solver.Machine.Image X86
open LinkedBlock (Block State code mirror)
open Solver.Isa.Jit.Expansion.X64 (fetch)

/-- From any memory in which the slot names the destination and the
destination holds the checked bytes, every weakly fair interleaved run from the
transfer leaves the range. -/
def FairExit (slot pc : Nat) (xs : Block) : Prop :=
  ∀ (p : Platform) (s : State p) (i : CpuId) (m : Mem),
    (pointer slot).load (mirror m) 0 = pc →
    (fetch (mirror m) pc xs.flatten.length).map UInt8.toBitVec = xs.flatten →
    let g := LinkedGraph.layout (BitVec.ofNat 64 pc) xs
    let init := start m slot s i xs
    (∃ r : Run (LinkedGraph.shared p i g true),
      r.state 0 = init ∧ r.WeaklyFair (LinkedGraph.selected p i g)) ∧
    ∀ r : Run (LinkedGraph.shared p i g true), r.state 0 = init →
      r.WeaklyFair (LinkedGraph.selected p i g) → ∃ n, r.Takes (LinkedGraph.exits p i g) n

/-- Back edges are rejected: they carry no exit guarantee. -/
def Row.fairExit (r : Row) : Bool :=
  LinkedGraph.accept r.pc r.body &&
    LinkedGraph.forwardTable (LinkedGraph.layout (BitVec.ofNat 64 r.pc) r.body)

theorem fairExit {slot pc : Nat} {xs : Block} (ok : LinkedGraph.accept pc xs = true)
    (up : LinkedGraph.forwardTable (LinkedGraph.layout (BitVec.ofNat 64 pc) xs) = true) :
    FairExit slot pc xs := by
  intro p s i m target bytes g init
  have good : LinkedGraph.Good g init i := by
    simp only [init, start, target]
    apply LinkedGraph.good_install s i m ok
    rw [fetch_mirror, bytes]
  have more : code init i ≠ [] := by
    have ne : xs ≠ [] := fun h => by simp [LinkedGraph.accept, h] at ok
    simpa only [init, start, LinkedBlock.code_install] using ne
  exact ⟨LinkedGraph.fair_run p i g init, fun r first fair => good.fairExit up more r first fair⟩

/-- The loaded image establishes both entry premises for the reported slot. -/
def SlotExit (img : Image) (r : Row) : Prop :=
  FairExit r.slot r.pc r.body ∧ ∀ prior, let m := store img prior
    (pointer r.slot).load (mirror m) 0 = r.pc ∧
    (fetch (mirror m) r.pc r.body.flatten.length).map UInt8.toBitVec = r.body.flatten

theorem Receipt.slotExit {f : File} {img : Image} {r : Row} (receipt : Receipt f img r)
    (ok : r.fairExit = true) : SlotExit img r := by
  simp only [Row.fairExit, Bool.and_eq_true] at ok
  have ne : r.body ≠ [] := fun h => by simp [LinkedGraph.accept, h] at ok
  refine ⟨fairExit ok.1 ok.2, fun prior => ?_⟩
  have h := receipt.2 prior
  exact ⟨h.2.1, h.2.2.1 ne⟩

theorem batchExits {f : File} {img : Image} {rows : List Row} {flags : List Bool}
    (receipts : ∀ r ∈ rows, Receipt f img r)
    (checked : rows.map Row.fairExit = flags) :
    ∀ k (h : k < rows.length), flags[k]? = some true → SlotExit img rows[k] := by
  subst flags
  intro k h flag
  apply (receipts _ (List.getElem_mem h)).slotExit
  simpa only [List.getElem?_map, List.getElem?_eq_getElem h, Option.map_some,
    Option.some.injEq] using flag

end Solver.EndToEnd.LinkedPointer


/-! Close a preserving counter summary against a whole loaded function.
The selected CPU can read any data, including the counter. Graph steps
stutter on the resource stack until RET. A tail transfer cannot discharge
the return obligation. Interference can change the word, so at each mixed
cut the guarantee is relative to the word at that cut. -/

namespace Solver.EndToEnd.PreemptionClosure
open Solver.Core Solver.Resource Solver.Resource.Shared
open LinkedBlock (cpu code install platform)
open LinkedGraph (Table Good machine)
open Solver.Binary.Artifact (File)
open X86

variable {p : Platform} {i : CpuId} {g : Table}

/-- A fixed linear address, e.g. the entry GS base plus a displacement.
Use the same little-endian dword read as the ISA, including address wrap. -/
def counter (i : CpuId) (addr : Val) (s : LinkedBlock.State p) : Nat :=
  ((cpu s i).readMem .d addr).toNat

def observe (i : CpuId) (addr : Val) (th : Thread) (s : LinkedBlock.State p) : World :=
  ⟨counter i addr s, false, [if code s i = [] then [] else th.start.stack]⟩

def returnsOnly (g : Table) : Bool :=
  LinkedGraph.allNodes g fun _ _ a =>
    match a with
    | .scalar .exit => true
    | _ => !a.done

/-- Both binding obligations are consequences of byte execution. In
particular no hypothesis about the effects of the function is required. -/
theorem binding {t : Tree} {th : Thread} {s : LinkedBlock.State p}
    (good : Good g s i) (live : code s i ≠ []) (ret : returnsOnly g = true)
    (valid : th.Checked t) (silent : th.block.acts = []) (exit : th.block.ret = true)
    (addr : Val) {frame : Nat} (split : counter i addr s = frame + th.held) :
    AllAssumptionsHold (Shared.residual t (machine p i g true) s
      (observe i addr th) frame [th]) := by
  refine ⟨by simp [observe, start, live, split], ?_, trivial⟩
  intro u l v reach step
  have ok := ((LinkedGraph.verified good).reachPost u reach).1
  obtain ⟨_, more, b, a, mem, dec, _, run⟩ := LinkedGraph.checked_step ok step
  have same : counter i addr v = counter i addr u := by
    simp only [counter, Cpu.readMem, (LinkedGraph.advance ok step).2.1]
  have control := congrArg (fun x => code x i) run
  simp only [LinkedBlock.code_install] at control
  cases done : a.done with
  | false =>
    have eq : observe i addr th v = observe i addr th u := by
      simp [observe, same, control, done]
    rw [eq]
    exact .refl _
  | true =>
    have only := List.all_eq_true.mp ret _ mem
    simp only [dec] at only
    have isRet : a = .scalar .exit := by
      split at only
      · rfl
      · simp [done] at only
    subst a
    simp only [observe, same, control, done, ite_true, more, ite_false, Thread.start,
      initial, silent]
    exact .tail (.refl _) (.thread [] [] (.ret valid.found valid.first exit))

/-- A checked function whose entry block returns without a resource action. -/
def accepts (f : Fn) (b : Resource.Block) : Bool :=
  check (.leaf 0 f) && decide (f.sum.req = 0) && decide (f.sum.deltas = [0]) &&
    b.acts.isEmpty && b.ret && Shared.localGraph (.leaf 0 f)

/-- Every possible split of the actual word yields a valid framed resource
contract. Taking the whole word as the frame is always possible. -/
def Closed (g : Table) (i : CpuId) (s : LinkedBlock.State p) (f : Fn)
    (b : Resource.Block) : Prop :=
  ∀ (addr : Val) (frame held : Nat), counter i addr s = frame + held →
    let th : Thread := ⟨0, f, b, held⟩
    Adequate (machine p i g true) s (observe i addr th) frame th

theorem closed {s : LinkedBlock.State p} {f : Fn} {b : Resource.Block}
    (good : Good g s i) (live : code s i ≠ []) (ret : returnsOnly g = true)
    (first : f.blocks[0]? = some b) (ok : accepts f b = true) : Closed g i s f b := by
  simp only [accepts, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at ok
  obtain ⟨⟨⟨⟨⟨checked, req⟩, net⟩, silent⟩, exit⟩, loc⟩ := ok
  intro addr frame held split th
  have valid : th.Checked (.leaf 0 f) := ⟨rfl, first, by simp [th, req], loc⟩
  exact adequate checked valid net (binding good live ret valid silent exit addr split)

/-- A completed invocation restores every entry word, without an ownership
or nonzero precondition on the caller. -/
theorem Closed.balance {s u : LinkedBlock.State p} {f : Fn} {b : Resource.Block}
    (cert : Closed g i s f b) (reach : Reachable (machine p i g true) s u)
    (done : code u i = []) (addr : Val) : counter i addr u = counter i addr s := by
  obtain ⟨_, _, _, _, returned⟩ := (cert addr (counter i addr s) 0 rfl).owned u reach
  exact (returned (by simp [observe, done])).2

/-- At return the full readout is restored, including any packed flags. -/
theorem Closed.balanceMask {s u : LinkedBlock.State p} {f : Fn} {b : Resource.Block}
    (cert : Closed g i s f b) (reach : Reachable (machine p i g true) s u)
    (done : code u i = []) (addr : Val) (mask : Nat) :
    counter i addr u &&& mask = counter i addr s &&& mask := by
  rw [cert.balance reach done addr]

/-- The counter guarantee starts at the loaded entry and can also be
re-established after arbitrary graph-preserving interference. -/
def Receipt (file : File) (table slot pc n : Nat) (xs : LinkedBlock.Block)
    (f : Fn) (b : Resource.Block) : Prop :=
  file.function table slot pc n = true ∧ xs.flatten.length = n ∧ xs ≠ [] ∧
  ∃ img, Machine.Image.parse file.bytes false = some img ∧ ∀ prior,
    let m := LinkedPointer.store img prior
    Machine.Image.Loaded img (LinkedBlock.mirror m) ∧
    ∀ (p : Platform) (s : LinkedBlock.State p) (i : CpuId),
      let g := LinkedGraph.layout (BitVec.ofNat 64 pc) xs
      let entry := install s i { cpu s i with mem := m, rip := BitVec.ofNat 64 pc, ms := none } xs
      Closed g i entry f b ∧ ∀ tr u, Core.Steps (LinkedGraph.shared p i g true) entry tr u →
        code u i ≠ [] → Closed g i u f b

theorem replay {file : File} {table slot pc n : Nat} {xs : LinkedBlock.Block}
    {f : Fn} {b : Resource.Block}
    (linked : LinkedGraph.InterleavedReceipt file table slot pc n xs)
    (ret : returnsOnly (LinkedGraph.layout (BitVec.ofNat 64 pc) xs) = true)
    (first : f.blocks[0]? = some b) (ok : accepts f b = true) :
    Receipt file table slot pc n xs f b := by
  obtain ⟨sym, len, ne, img, parsed, loaded⟩ := linked
  refine ⟨sym, len, ne, img, parsed, fun prior => ⟨(loaded prior).1, ?_⟩⟩
  intro p s i g entry
  have mixed := (loaded prior).2 p s i
  have good : Good g entry i := (mixed [] entry (.refl _)).2.1.initPre
  exact ⟨closed good (by simpa [entry] using ne) ret first ok,
    fun tr u path live => closed (mixed tr u path).2.1.initPre live ret first ok⟩

end Solver.EndToEnd.PreemptionClosure
