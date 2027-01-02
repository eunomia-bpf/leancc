import Solver.Core.Contract
import Solver.Resource.Compose
import Solver.ThirdParty.Iris
import Iris.Algebra.Auth
import Iris.Algebra.Numbers

/-!
# Checked summaries on a shared counter

`Resource.sound` describes a function that has a counter to itself. Here any
number of threads interleave on one counter. Each thread is given a share of
the initial value that covers the entry requirement of its function. Then no
thread underflows, and every step changes only the share of the acting thread.

The shared step reads the shared value alone. Shares are proof state. Each
counter action is a single step, so the atomicity of the real operation is a
premise of any use on a machine.

A restore or a constant write stores an absolute value, which would discard the
shares of other threads. The functions a thread can call therefore neither save,
restore nor set, and claim no constant outcome. Other functions of the same tree
are unrestricted.
-/

namespace Solver.Resource.Shared
open Solver.Core

/-- One counter and one call stack for each thread. -/
structure World where
  count : Nat
  failed : Bool
  stacks : List (List Frame)

/-- Any one thread takes a step against the shared counter. -/
inductive Step (t : Tree) : World → World → Prop where
  | thread {c c' f' k k'} (pre post : List (List Frame)) :
      Resource.Step t ⟨c, false, k⟩ ⟨c', f', k'⟩ →
      Step t ⟨c, false, pre ++ k :: post⟩ ⟨c', f', pre ++ k' :: post⟩

inductive Steps (t : Tree) : World → World → Prop where
  | refl (w) : Steps t w w
  | tail {w u v} : Steps t w u → Step t u v → Steps t w v

theorem Steps.trans {t : Tree} {w u v : World} (a : Steps t w u) (b : Steps t u v) :
    Steps t w v := by
  induction b with
  | refl => exact a
  | tail _ step ih => exact .tail ih step

/-- Actions whose effect does not depend on the whole counter value. -/
def local_ : Act → Bool
  | .save | .restore | .set _ => false
  | _ => true

def localGraph (t : Tree) : Bool :=
  t.toList.all fun F => F.sum.consts.isEmpty && F.blocks.all fun B => B.acts.all local_

/-- A local action whose callee, if it has one, is in `ids`. -/
def within (ids : List Nat) : Act → Bool
  | .call g => ids.contains g
  | a => local_ a

/-- `ids` is a call-closed set of functions of `t` with local actions and no
constant outcome. It need not be minimal. -/
def localSet (t : Tree) (ids : List Nat) : Bool :=
  ids.all fun f => (t.lookup f).any fun F =>
    F.sum.consts.isEmpty && F.blocks.all fun B => B.acts.all (within ids)

/-- The functions in `S` use local actions, call only into `S` and claim no
constant outcome. -/
structure Scope (t : Tree) (S : Nat → Prop) : Prop where
  consts : ∀ {f F}, S f → t.lookup f = some F → F.sum.consts = []
  acts : ∀ {f F} {b : Nat} {B : Block}, S f → t.lookup f = some F → F.blocks[b]? = some B →
    ∀ a ∈ B.acts, local_ a = true ∧ ∀ g, a = .call g → S g

/-- No execution of `f` reaches an action that depends on the whole counter. -/
def Local (t : Tree) (f : Nat) : Prop := ∃ S : Nat → Prop, S f ∧ Scope t S

/-- A tree that is local throughout is local for every function. -/
theorem Local.whole {t : Tree} (ok : localGraph t = true) (f : Nat) : Local t f := by
  have fn {g G} (hg : t.lookup g = some G) :=
    Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok G (Tree.member hg))
  refine ⟨fun _ => True, trivial, fun _ hg => List.isEmpty_iff.mp (fn hg).1, ?_⟩
  intro g G b B _ hg hb a mem
  exact ⟨List.all_eq_true.mp (List.all_eq_true.mp (fn hg).2 B (List.mem_of_getElem? hb)) a mem,
    fun _ _ => trivial⟩

/-- A checked set of functions suffices, whatever else the tree holds. -/
theorem Local.ofSet {t : Tree} {ids : List Nat} {f : Nat} (ok : localSet t ids = true)
    (mem : f ∈ ids) : Local t f := by
  have fn {g G} (gs : g ∈ ids) (hg : t.lookup g = some G) :
      G.sum.consts.isEmpty = true ∧ G.blocks.all (fun B => B.acts.all (within ids)) = true := by
    have one := List.all_eq_true.mp ok g gs
    rw [hg] at one
    exact Bool.and_eq_true_iff.mp one
  refine ⟨(· ∈ ids), mem, fun gs hg => List.isEmpty_iff.mp (fn gs hg).1, ?_⟩
  intro g G b B gs hg hb a am
  have one := List.all_eq_true.mp
    (List.all_eq_true.mp (fn gs hg).2 B (List.mem_of_getElem? hb)) a am
  cases a with
  | call h =>
    refine ⟨rfl, fun _ same => ?_⟩
    cases same
    exact List.contains_iff_mem.mp one
  | _ => exact ⟨one, nofun⟩

private def LocalStack (S : Nat → Prop) (k : List Frame) : Prop :=
  ∀ fr ∈ k, S fr.fn ∧ ∀ a ∈ fr.rest, local_ a = true ∧ ∀ g, a = .call g → S g

private theorem localOutcome {t : Tree} {S : Nat → Prop} (ok : Scope t S) {f : Nat} {F : Fn}
    (fs : S f) (hf : t.lookup f = some F) {n c : Nat} (out : F.sum.Outcome n c) :
    ∃ d ∈ F.sum.deltas, (c : Int) = n + d := by
  rcases out with moved | fixed
  · exact moved
  · rw [ok.consts fs hf] at fixed
    simp at fixed

private theorem localStep {t : Tree} {S : Nat → Prop} (ok : Scope t S) {s u : Resource.State}
    (step : Resource.Step t s u) (h : LocalStack S s.stack) : LocalStack S u.stack := by
  cases step <;> intro fr mem <;> simp only [LocalStack, List.mem_cons] at h mem
  case call hg hB =>
    have caller := h _ (.inl rfl)
    rcases mem with rfl | rfl | mem
    · have gs := (caller.2 _ (List.mem_cons_self ..)).2 _ rfl
      exact ⟨gs, ok.acts gs hg hB⟩
    · exact ⟨caller.1, fun a am => caller.2 a (List.mem_cons_of_mem _ am)⟩
    · exact h _ (.inr mem)
  case jump hf _ _ hN =>
    rcases mem with rfl | mem
    · have fs := (h _ (.inl rfl)).1
      exact ⟨fs, ok.acts fs hf hN⟩
    · exact h _ (.inr mem)
  case ret => exact h _ (.inr mem)
  all_goals
    rcases mem with rfl | mem
    · have top := h _ (.inl rfl)
      exact ⟨top.1, fun a am => top.2 a (List.mem_cons_of_mem _ am)⟩
    · exact h _ (.inr mem)

private theorem localRun {t : Tree} {S : Nat → Prop} (ok : Scope t S) {s u : Resource.State}
    (run : Resource.Steps t s u) (h : LocalStack S s.stack) : LocalStack S u.stack := by
  induction run with
  | refl => exact h
  | tail _ step ih => exact localStep ok step ih

/-- A thread runs `root`, whose entry block is `block`, and starts with `held`
units of the counter. -/
structure Thread where
  root : Nat
  fn : Fn
  block : Block
  held : Nat

structure Thread.Checked (t : Tree) (th : Thread) : Prop where
  found : t.lookup th.root = some th.fn
  first : th.fn.blocks[0]? = some th.block
  covered : th.fn.sum.req ≤ th.held
  loc : Local t th.root

def Thread.start (th : Thread) : Resource.State := Resource.initial th.root th.block th.held

/-- `frame` is the part of the counter that no listed thread owns. -/
def start (frame : Nat) (threads : List Thread) : World :=
  ⟨frame + (threads.map Thread.held).sum, false, threads.map (fun th => th.start.stack)⟩

/-- `locals` pairs each thread with its own view of the counter, which is its
share. The view is an execution of the single-thread semantics. -/
structure Split (t : Tree) (frame : Nat) (threads : List Thread) (w : World)
    (locals : List (Thread × Resource.State)) : Prop where
  threads : locals.map Prod.fst = threads
  stacks : w.stacks = locals.map (fun p => p.2.stack)
  count : w.count = frame + (locals.map (fun p => p.2.count)).sum
  live : w.failed = false
  runs : ∀ p ∈ locals, Resource.Steps t p.1.start p.2

/-- A step that a thread can take on a larger counter is a step on its share,
provided that no step from the share fails. -/
private theorem onShare {t : Tree} {h other c' : Nat} {f' : Bool} {k k' : List Frame}
    (step : Resource.Step t ⟨h + other, false, k⟩ ⟨c', f', k'⟩)
    (safe : ∀ u, Resource.Step t ⟨h, false, k⟩ u → u.failed = false)
    (loc : ∀ fr ∈ k, fr.rest.all local_ = true) :
    ∃ h', c' = h' + other ∧ f' = false ∧ Resource.Step t ⟨h, false, k⟩ ⟨h', false, k'⟩ := by
  generalize before : (⟨h + other, false, k⟩ : Resource.State) = s at step
  generalize after : (⟨c', f', k'⟩ : Resource.State) = u at step
  cases step <;> simp only [Resource.State.mk.injEq] at before after <;>
    obtain ⟨hc, -, rfl⟩ := before <;> obtain ⟨rfl, rfl, rfl⟩ := after
  case acq n r v k => exact ⟨h + n, by omega, rfl, .acq⟩
  case rel f b n r v k le =>
    by_cases enough : n ≤ h
    · exact ⟨h - n, by omega, rfl, .rel enough⟩
    · exact absurd (safe _ (.relShort (by omega))) (by simp)
  case relShort f b n r v k short =>
    exact absurd (safe _ (.relShort (show h < n by omega))) (by simp)
  case need =>
    cases h with
    | zero => exact absurd (safe _ .needZero) (by simp)
    | succ h => exact ⟨h + 1, by omega, rfl, .need⟩
  case save => exact absurd (loc _ (List.mem_cons_self ..)) (by simp [local_])
  case restore => exact absurd (loc _ (List.mem_cons_self ..)) (by simp [local_])
  case restoreUnset => exact absurd (loc _ (List.mem_cons_self ..)) (by simp [local_])
  case set => exact absurd (loc _ (List.mem_cons_self ..)) (by simp [local_])
  case needZero f b r v k =>
    obtain rfl : h = 0 := by omega
    exact absurd (safe _ .needZero) (by simp)
  case call hg hB => exact ⟨h, hc.symm, rfl, .call hg hB⟩
  case jump hf hB hj hN => exact ⟨h, hc.symm, rfl, .jump hf hB hj hN⟩
  case ret hf hB hr => exact ⟨h, hc.symm, rfl, .ret hf hB hr⟩

variable {t : Tree} {frame : Nat} {threads : List Thread}

/-- The single-thread safety of one member of a split. -/
theorem Split.safe {w : World} {locals : List (Thread × Resource.State)}
    (ok : check t = true) (valid : ∀ th ∈ threads, th.Checked t)
    (split : Split t frame threads w locals) {p : Thread × Resource.State} (mem : p ∈ locals) :
    Resource.Safe p.1.fn.sum p.1.held p.2 := by
  have good := valid p.1 (split.threads ▸ List.mem_map_of_mem mem)
  exact sound ok good.found good.first good.covered (split.runs p mem)

private theorem split_start (frame : Nat) (threads : List Thread) :
    Split t frame threads (start frame threads) (threads.map fun th => (th, th.start)) := by
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · simp [Function.comp_def]
  · simp [start, Function.comp_def]
  · simp [start, Function.comp_def, Thread.start, Resource.initial]
  · intro p mem
    obtain ⟨th, _, rfl⟩ := List.mem_map.mp mem
    exact .refl _

/-- One shared step moves exactly one thread. All other shares are unchanged. -/
theorem Split.step (ok : check t = true) (valid : ∀ th ∈ threads, th.Checked t)
    {w w' : World} {locals : List (Thread × Resource.State)}
    (split : Split t frame threads w locals) (step : Step t w w') :
    ∃ pre th s s' post, locals = pre ++ (th, s) :: post ∧
      Split t frame threads w' (pre ++ (th, s') :: post) ∧ Resource.Step t s s' := by
  cases step with
  | @thread c c' f' k k' before after one =>
    have stacks := split.stacks
    simp only at stacks
    obtain ⟨pre, rest, rfl, rfl, tail⟩ := List.map_eq_append_iff.mp stacks.symm
    obtain ⟨⟨th, h, failed, k₀⟩, post, rfl, stack, rfl⟩ := List.map_eq_cons_iff.mp tail
    simp only at stack
    subst k₀
    have mem : (th, (⟨h, failed, k⟩ : Resource.State)) ∈ pre ++ (th, ⟨h, failed, k⟩) :: post := by
      simp
    have good := split.safe ok valid mem
    obtain rfl : failed = false := good.noUnderflow
    have count := split.count
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at count
    obtain ⟨other, total⟩ : ∃ other,
        other = frame + (pre.map (fun p => p.2.count)).sum +
          (post.map (fun p => p.2.count)).sum := ⟨_, rfl⟩
    obtain rfl : c = h + other := by omega
    have safe : ∀ u, Resource.Step t ⟨h, false, k⟩ u → u.failed = false := by
      intro u next
      have who := valid th (split.threads ▸ List.mem_map_of_mem mem)
      exact (sound ok who.found who.first who.covered
        ((split.runs _ mem).tail next)).noUnderflow
    have loc : ∀ fr ∈ k, fr.rest.all local_ = true := by
      have who := valid th (split.threads ▸ List.mem_map_of_mem mem)
      obtain ⟨S, root, scope⟩ := who.loc
      have stack : LocalStack S k := by
        refine localRun scope (split.runs _ mem) ?_
        intro fr member
        simp only [Thread.start, Resource.initial, List.mem_singleton] at member
        subst member
        exact ⟨root, scope.acts root who.found who.first⟩
      exact fun fr member => List.all_eq_true.mpr fun a am => ((stack fr member).2 a am).1
    obtain ⟨h', rfl, rfl, own⟩ := onShare one safe loc
    refine ⟨pre, th, _, ⟨h', false, k'⟩, post, rfl, ⟨?_, ?_, ?_, rfl, ?_⟩, own⟩
    · simpa using split.threads
    · simp
    · simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
      omega
    · intro p member
      rcases List.mem_append.mp member with left | right
      · exact split.runs p (List.mem_append_left _ left)
      · rcases List.mem_cons.mp right with rfl | right
        · exact (split.runs _ mem).tail own
        · exact split.runs p (List.mem_append_right _ (List.mem_cons_of_mem _ right))

/-- Every interleaving splits into single-thread executions. -/
theorem reachable_split (ok : check t = true) (valid : ∀ th ∈ threads, th.Checked t)
    {w : World} (run : Steps t (start frame threads) w) :
    ∃ locals, Split t frame threads w locals := by
  induction run with
  | refl => exact ⟨_, split_start frame threads⟩
  | tail _ step ih =>
    obtain ⟨_, split⟩ := ih
    obtain ⟨_, _, _, _, _, _, next, _⟩ := split.step ok valid step
    exact ⟨_, next⟩

private theorem sum_le {α : Type} (l : List α) (f g : α → Nat) (le : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    have := le x List.mem_cons_self
    have := ih fun y mem => le y (List.mem_cons_of_mem _ mem)
    omega

structure Safe (frame : Nat) (threads : List Thread) (w : World) : Prop where
  noUnderflow : w.failed = false
  kept : frame ≤ w.count
  bounded : w.count ≤ frame + (threads.map fun th => th.held + th.fn.sum.peak).sum
  /-- With every stack empty, each thread has applied one of its net changes. -/
  returned : (∀ k ∈ w.stacks, k = []) → ∃ final : List (Thread × Nat),
    final.map Prod.fst = threads ∧ w.count = frame + (final.map Prod.snd).sum ∧
      ∀ p ∈ final, ∃ d ∈ p.1.fn.sum.deltas, (p.2 : Int) = p.1.held + d

theorem sound_shared (ok : check t = true) (valid : ∀ th ∈ threads, th.Checked t)
    {w : World} (run : Steps t (start frame threads) w) : Safe frame threads w := by
  obtain ⟨locals, split⟩ := reachable_split ok valid run
  have count := split.count
  refine ⟨split.live, by omega, ?_, fun done => ?_⟩
  · have le := sum_le locals (fun p => p.2.count) (fun p => p.1.held + p.1.fn.sum.peak)
      fun p mem => (split.safe ok valid mem).bounded
    have same : locals.map (fun p => p.1.held + p.1.fn.sum.peak) =
        threads.map (fun th => th.held + th.fn.sum.peak) := by
      rw [← split.threads, List.map_map]; rfl
    rw [same] at le
    omega
  · refine ⟨locals.map fun p => (p.1, p.2.count), ?_, ?_, ?_⟩
    · simpa [Function.comp_def] using split.threads
    · simpa [Function.comp_def] using count
    · intro p mem
      obtain ⟨q, member, rfl⟩ := List.mem_map.mp mem
      have who := valid q.1 (split.threads ▸ List.mem_map_of_mem member)
      obtain ⟨S, root, scope⟩ := who.loc
      exact localOutcome scope root who.found ((split.safe ok valid member).returned
        (done _ (split.stacks ▸ List.mem_map_of_mem (f := fun p => p.2.stack) member)))

section Ownership
open _root_.Iris _root_.Iris.OFE _root_.Iris.ORA _root_.CommMonoidLike

scoped instance : COFE Nat := COFE.ofDiscrete _
scoped instance : OFE.Discrete Nat := ⟨fun h => h⟩
scoped instance : LeftCancelAdd Nat := ⟨Nat.add_left_cancel⟩
scoped instance : UCMRA Nat := CommMonoidLike.instUCMRA

/-- The authority holds the counter and the fragment holds one share. -/
def view (count share : Nat) : Auth Nat := (● count) • ◯ share

/-- Replacing one share is a frame-preserving update, so any assertion owned
separately, including the other shares, survives it. -/
theorem view_update {c h c' h' : Nat} (same : c + h' = c' + h) (R : UPred (Auth Nat)) :
    UPred.ownM (view c h) ∗ R ⊢ |==> (UPred.ownM (view c' h') ∗ R) :=
  UPred.ownM_update_frame (Auth.auth_update (leftCancelAdd_local_update same)) R

/-- Every step of a reachable world is an ownership update of the acting
thread's share. -/
theorem owned_step (ok : check t = true) (valid : ∀ th ∈ threads, th.Checked t)
    {w w' : World} {locals : List (Thread × Resource.State)}
    (split : Split t frame threads w locals) (step : Step t w w') :
    ∃ pre th s s' post, locals = pre ++ (th, s) :: post ∧
      Split t frame threads w' (pre ++ (th, s') :: post) ∧
      ∀ R : UPred (Auth Nat),
        UPred.ownM (view w.count s.count) ∗ R ⊢
          |==> (UPred.ownM (view w'.count s'.count) ∗ R) := by
  obtain ⟨pre, th, s, s', post, eq, next, _⟩ := split.step ok valid step
  refine ⟨pre, th, s, s', post, eq, next, view_update ?_⟩
  have before := split.count
  have after := next.count
  rw [eq] at before
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at before after
  omega

end Ownership

section Machine
variable {P : Platform}

def contract (read : MachineState P → World) (frame : Nat) (threads : List Thread) :
    Contract P where
  pre m := read m = start frame threads
  post m := Safe frame threads (read m)
  rely _ _ := True
  guarantee _ _ := True
  traceSafe _ := True

/-- The observation of the counter and the stacks is a premise. One machine
step may correspond to no shared step or to several. -/
def residual (t : Tree) (M : MachineSemantics P) (init : MachineState P)
    (read : MachineState P → World) (frame : Nat) (threads : List Thread) : List Assumption :=
  [⟨"entry, call stacks, shares and counter binding", .binaryBinding,
      read init = start frame threads⟩,
   ⟨"atomic counter actions, control flow and excluded writers", .binaryBinding,
    ∀ m l m', Reachable M init m → M.step m l m' → Steps t (read m) (read m')⟩]

theorem verified (ok : check t = true) (valid : ∀ th ∈ threads, th.Checked t)
    (M : MachineSemantics P) (init : MachineState P) (read : MachineState P → World)
    (ledger : AllAssumptionsHold (residual t M init read frame threads)) :
    ContractSatisfied M init (contract read frame threads) := by
  have first := ledger.1
  refine ⟨first, fun _ _ _ _ _ => trivial, ?_, fun _ _ _ => trivial⟩
  intro m reach
  have both : Reachable M init m ∧ Steps t (start frame threads) (read m) := by
    refine Reachable.invariant_induction (M := M) (init := init)
      (Inv := fun m => Reachable M init m ∧ Steps t (start frame threads) (read m))
      ⟨.refl _, by rw [first]; exact .refl _⟩ ?_ m reach
    intro a l b h step
    exact ⟨h.1.step step, h.2.trans (ledger.2.1 a l b h.1 step)⟩
  exact sound_shared ok valid both.2

end Machine
end Solver.Resource.Shared
