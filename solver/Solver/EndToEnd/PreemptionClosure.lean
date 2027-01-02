import Solver.Iris.Adequacy
import Solver.EndToEnd.LinkedInterleave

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
  have valid : th.Checked (.leaf 0 f) := ⟨rfl, first, by simp [th, req], Shared.Local.whole loc _⟩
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
