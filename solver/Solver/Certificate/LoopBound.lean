import Solver.Certificate.Cutpoint
import Solver.Llvm.Loop
import Solver.Llvm.ReducedProduct

/-! Path-sensitive step bounds for cyclic SSA. Replay follows a worklist of
block visits, carrying the predecessor snapshot and the cost already spent.
The search fuel counts visits across all paths. It is independent of the
longest path, and exhaustion leaves the obligation open. -/
namespace Solver.Certificate.LoopBound
open Solver.Core Solver.Machine Solver.EndToEnd Klean.Llvm Klean.Llvm.Effect
open Klean.Llvm.Effect.Hardware
open Klean.Llvm.Reduced (Env Holds Valid)

def constant (e : Env) (w : Nat) (v : Val) : Option Word := do
  let some s ← Reduced.read e w v | none
  guard (s.lo == s.hi)
  return s.lo

theorem constant_sound {r : Rt} {e : Env} {w x : Nat} {v : Val}
    (h : Holds r e) (ok : constant e w v = some x) :
    evalScalar r w v = some (.word x) := by
  unfold constant at ok
  cases eq : Reduced.read e w v with
  | none => simp [eq] at ok
  | some b =>
    cases b with
    | none => simp [eq] at ok
    | some s =>
      have same : s.lo = s.hi := by
        apply Classical.byContradiction
        intro ne
        simp [eq, guard, ne, failure] at ok
      simp [eq, guard, same] at ok
      have hv := Reduced.read_sound h w v
      rw [eq] at hv
      obtain ⟨y, hy, lo, hi⟩ := hv
      rw [hy, show y = x by simp only [Word] at *; omega]

/-- Keep exact integer recurrences, using the evaluator's overflow and
poison rules. Pointer ordering still depends on the runtime. -/
def exactResult (e : Env) : Instr → Option Word
  | .icmp pred (.int w) a b => do
    let m := Reduced.width w
    return if compareInt pred m (← constant e m a) (← constant e m b) then 1 else 0
  | .binop op fl w a b => do
    let m := Reduced.width w
    let x ← constant e m a
    let y ← constant e m b
    let .word z ← evalBinary op fl m (.word x) (.word y) | none
    return z
  | _ => none

private theorem exactResult_sound {r t : Rt} {e : Env} {n : String} {i : Instr} {x : Word}
    (h : Holds r e) (ok : exactResult e i = some x)
    (run : applyInstr r (some n) i = some t) : t.get n = some (.word x) := by
  unfold exactResult at ok
  split at ok
  · rename_i pred w a b
    have width : (if (IcmpType.int w == 0) then 32 else (IcmpType.int w).bits) = Reduced.width w := rfl
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ok
    obtain ⟨_, ha, _, hb, rfl⟩ := ok
    simp only [applyInstr, width, constant_sound h ha, constant_sound h hb,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at run
    subst t
    simp [Rt.bindResult, Rt.set, Rt.get, Reduced.width]
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
    obtain ⟨_, ha, _, hb, z, hz, eq⟩ := ok
    cases z <;> cases eq
    simp only [applyInstr, ← Reduced.width.eq_def, constant_sound h ha, constant_sound h hb,
      hz, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at run
    subst t
    simp [Rt.bindResult, Rt.set, Rt.get]
  · contradiction

def advance (a : Reduced.State) (st : Stmt) : Reduced.State :=
  match st.result, exactResult a.regs st.body with
  | some n, some x => ⟨Reduced.put a.regs n (Reduced.exactWord x), none⟩
  | _, _ => Reduced.advance a st

private theorem advance_sound {r t : Rt} {a : Reduced.State} {st : Stmt}
    (h : Valid r a) (inside : internal r st.body = true)
    (run : applyInstr r st.result st.body = some t) : Valid t (advance a st) := by
  have base := Reduced.advance_sound h inside run
  unfold advance
  split
  · rename_i n x name eq
    refine ⟨fun m => ?_, trivial⟩
    rw [Reduced.lookup_put]
    split
    · subst m
      rw [name] at run
      exact ⟨x, exactResult_sound h.1 eq run, Nat.le_refl _, Nat.le_refl _⟩
    · rename_i ne
      simpa only [Reduced.advance, name, Reduced.lookup_put, ite_eq_right ne] using base.1 m
  · exact base

def successors (e : Env) (term : Term) : List String :=
  match term with
  | .cbr c yes no =>
    match constant e 1 c with
    | some x => [if maskU 1 x != 0 then yes else no]
    | none => SSA.targets term
  | .switch v d cases =>
    match constant e 64 v with
    | some x => [((cases.find? fun c => mask 64 c.value == maskU 64 x).map Case.target).getD d]
    | none => SSA.targets term
  | _ => SSA.targets term

theorem successors_sound {r : Rt} {e : Env} {ty : Ty} {term : Term} {l : String}
    (h : Holds r e) (run : finish r ty term = some (.jump l)) : l ∈ successors e term := by
  have all := SSA.jump run
  unfold successors
  split <;> try exact all
  all_goals
    split <;> try exact all
    rename_i x known
    simp [finish, controlWord, evalVal, constant_sound h known, Scalar.concrete] at run
    simp [← run]

structure Visit where
  pred : String
  label : String
  regs : Env
  spent : Nat

def initial : Visit := ⟨"", "entry", [], 0⟩

def cost (v : Visit) (b : Block) := v.spent + b.body.length + 1

def expand (v : Visit) (b : Block) : List Visit :=
  let out := b.body.foldl advance ⟨v.regs, some (.phi v.pred v.regs)⟩
  (successors out.regs b.term).map fun dst => ⟨b.label, dst, out.regs, cost v b⟩

def explore (fn : Fn) : Nat → Nat → List Visit → Option Nat
  | _, peak, [] => some peak
  | 0, _, _ :: _ => none
  | fuel+1, peak, v :: pending => do
    let b ← fn.blocks.find? (·.label == v.label)
    explore fn fuel (max peak (cost v b)) (expand v b ++ pending)

def bound (fn : Fn) (fuel : Nat) : Option Nat :=
  if Cutpoint.internalBody fn then explore fn fuel 0 [initial] else none

private def after (P : Control → Prop) : Outcome → Prop
  | .tau u => P u
  | .ret v => P (.halted v)
  | .vis _ k => ∀ res, P (k res)

/-- The return of an external call, as in `Dispatch.CallReturn`: only the
result register of the caller may change. -/
private def Resumes (P : Control → Prop) (f : Frame) : Prop :=
  ∀ name a rest (t : Rt), f.block.body = ⟨name, .call a⟩ :: rest →
    Effect.localCall a = false → (∀ m, name ≠ some m → t.get m = f.rt.get m) →
    P (Effect.resume f rest t)

/-- Universal over resolutions, effect replies and call returns, including
poison. Only a stopped control can meet a zero budget. -/
def Within : Nat → Control → Prop
  | 0, .running _ => False
  | n+1, .running f =>
    (∀ resolve, after (Within n) (next resolve f)) ∧ Resumes (Within n) f
  | _, _ => True

theorem Within.mono {n m : Nat} {u : Control} (h : Within n u) (le : n ≤ m) :
    Within m u := by
  induction n generalizing m u with
  | zero => cases u <;> cases m <;> first | trivial | contradiction
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      cases u <;> try trivial
      refine ⟨fun resolve => ?_, fun name a rest t body external keeps =>
        ih (h.2 name a rest t body external keeps) (by omega)⟩
      have step := h.1 resolve
      cases out : next resolve _ <;> rw [out] at step
      · exact ih step (by omega)
      · exact ih step (by omega)
      · exact fun res => ih (step res) (by omega)

theorem stopped (n : Nat) (why : String) : Within n (.faulted why) := by
  cases n <;> trivial

/-- Track the last comparison without changing exact path replay. -/
def lastTest (a : Reduced.State) (g : Option Reduced.Test) : List Stmt → Option Reduced.Test
  | [] => g
  | st :: rest => lastTest (advance a st) (Reduced.testOf a st) rest

/-- Even when the payload is arbitrary, a successful transfer consumes
a concrete address. Poison cannot be used to continue the block. -/
def addressOK (r : Rt) : Instr → Prop
  | .load _ ptr _ | .store _ ptr _ _ => ∃ p, evalVal r 64 ptr = some p
  | _ => True

private theorem address_internal {r : Rt} {ins : Instr} (ok : internal r ins = true) :
    addressOK r ins := by
  cases ins <;> try trivial
  case load ty ptr al | store ty ptr v al =>
    cases ty <;> simp only [internal, privatePtr] at ok <;> try contradiction
    split at ok <;> try contradiction
    exact ⟨_, by assumption⟩

private theorem address_external {r : Rt} {ty : Ty} {ptr : Val} {resolve : Resolve} {p w}
    (ok : access resolve r ty ptr = some (p, w)) : ∃ a, evalVal r 64 ptr = some a := by
  simp only [access, Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
  obtain ⟨_, _, a, get, _⟩ := ok
  exact ⟨a, get⟩

/-- Successful scalar steps retain the actual evaluator equation. Memory
responses are arbitrary and can change only the destination register. -/
structure Transfer (st : Stmt) (r t : Rt) : Prop where
  address : addressOK r st.body
  frame : ∀ m, st.result ≠ some m → t.get m = r.get m
  scalar : internal r st.body = true → applyInstr r st.result st.body = some t
  /-- An external pointer load replies through a single 64-bit word.
  Poison need not have a concrete value. -/
  loaded : ∀ k ptr align x, st = ⟨some k, .load .ptr ptr align⟩ →
    t.get k = some (.word x) → blockOf x = 0

inductive Run : Rt → List Stmt → Rt → Prop where
  | nil (r) : Run r [] r
  | cons {r t u st rest} : Transfer st r t → Run t rest u → Run r (st :: rest) u

/-- The suffix starting at the selected step includes that step. -/
theorem Transfer.suffix {a b t : Rt} {xs : List Stmt} {st : Stmt} {i : Nat}
    (step : Transfer st a b) (tail : Run b (xs.drop (i+1)) t)
    (hit : xs[i]? = some st) : Run a (xs.drop i) t := by
  obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp hit
  rw [List.drop_eq_getElem_cons lt, eq]
  exact .cons step tail

theorem block_effects {fn : Fn} {p : String} {term : Term} {body : List Stmt}
    {r : Rt} {a : Reduced.State} {n : Nat} {g : Option Reduced.Test}
    (h : Valid r a) (hg : Reduced.Implies r g)
    (go : ∀ t, Run r body t → Holds t (body.foldl advance a).regs → Reduced.Implies t (lastTest a g body) →
      ∀ l, finish t fn.ret term = some (.jump l) → ∀ b,
      fn.blocks.find? (·.label == l) = some b →
        Within n (.running ⟨fn, b, t.arrive p⟩)) :
    Within (n + body.length + 1) (.running ⟨fn, ⟨p, body, term⟩, r⟩) := by
  induction body generalizing r a g with
  | nil =>
    refine ⟨fun resolve => ?_, fun _ _ _ _ eq => nomatch eq⟩
    simp only [next, List.length_nil, Nat.add_zero]
    split
    · exact fun _ => stopped ..
    split
    · exact fun _ => stopped ..
    · cases n <;> trivial
    · rename_i dest run
      split
      · exact fun _ => stopped ..
      · exact go r (.nil _) h.1 hg dest run _ (by assumption)
  | cons st rest ih =>
    have tail (t : Rt) (step : Transfer st r t) (ht : Valid t (advance a st))
        (test : Reduced.Implies t (Reduced.testOf a st)) :
        Within (n + rest.length + 1) (.running ⟨fn, ⟨p, rest, term⟩, t⟩) :=
      ih ht test (fun u trace => go u (.cons step trace))
    have back (name : Option String) (c : Call) (eq : st = ⟨name, .call c⟩)
        (external : Effect.localCall c = false) (t : Rt)
        (keeps : ∀ m, name ≠ some m → t.get m = r.get m) :
        Within (n + rest.length + 1) (.running ⟨fn, ⟨p, rest, term⟩, t⟩) := by
      subst eq
      have move : Transfer ⟨name, .call c⟩ r t :=
        ⟨trivial, keeps, fun inside => absurd (external.symm.trans inside) Bool.false_ne_true,
          by intro _ _ _ _ eq; cases eq⟩
      have none : scalarCall c = none := by
        cases h : scalarCall c <;> simp_all [Effect.localCall]
      have eq : advance a ⟨name, .call c⟩ = Reduced.advance a ⟨name, .call c⟩ := by
        cases name <;> rfl
      refine tail t move ?_ trivial
      rw [eq]
      refine ⟨Reduced.update (st := ⟨name, .call c⟩) (t := t) h keeps (fun _ _ => ?_), trivial⟩
      simp [Reduced.inferValue, Reduced.scalarValue, none, Reduced.satisfies]
    refine ⟨fun resolve => ?_, fun name c rest' t body external keeps => ?_⟩
    case refine_2 =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj body
      exact back name c rfl external t keeps
    simp only [next, List.length_cons, ← Nat.add_assoc]
    split
    · rename_i inside
      split
      · rename_i run
        refine tail _ ⟨address_internal inside, Reduced.frame inside run, fun _ => run, ?_⟩
          (advance_sound h inside run) (Reduced.test_sound h run)
        rintro k ptr align x rfl
        contradiction
      · exact fun _ => stopped ..
    · rename_i outside
      obtain ⟨name, i⟩ := st
      cases i <;> simp only [internal, not_true_eq_false] at outside
      case call c =>
        have ext : scalarCall c = none := by
          cases h : scalarCall c <;> simp_all [Effect.localCall]
        have reply := back name c rfl (Bool.eq_false_iff.mpr outside)
        have bind (v : Scalar) := reply (r.bindResult name v) (by
          intro m ne
          cases name with
          | none => rfl
          | some k => exact Loop.get_set_ne _ _ (fun eq => ne (congrArg some eq.symm)))
        dsimp only
        split
        · intro res
          cases res <;> cases c.ret <;> first | exact bind _ | exact reply r (fun _ _ => rfl) | exact stopped ..
        · exact fun _ => stopped ..
      case load ty ptr al =>
        dsimp only
        split
        case _ pa w hit =>
          have addr := address_external hit
          have read (v : Scalar) (fit : ∀ x, v = .word x → blockOf x = 0) : Transfer ⟨name, .load ty ptr al⟩ r (r.bindResult name v) := by
            refine ⟨addr, ?_, fun h => (outside h).elim, ?_⟩
            case refine_2 =>
              rintro k _ _ x eq get
              cases eq
              simp only [Rt.bindResult, Loop.get_set_self, Option.some.injEq] at get
              exact fit x get
            intro m ne
            cases name with
            | none => rfl
            | some k => exact Loop.get_set_ne _ _ (fun eq => ne (congrArg some eq.symm))
          have loaded (v : Scalar) (fit : ∀ x, v = .word x → blockOf x = 0) : Valid (r.bindResult name v) (advance a ⟨name, .load ty ptr al⟩) := by
            have eq : advance a ⟨name, .load ty ptr al⟩ = Reduced.advance a ⟨name, .load ty ptr al⟩ := by
              cases name <;> rfl
            rw [eq]
            refine ⟨Reduced.update (st := ⟨name, .load ty ptr al⟩) (t := r.bindResult name v)
              h (read v fit).frame (fun _ _ => trivial), trivial⟩
          intro res
          have resumeLoad (v : Scalar) (fit : ∀ x, v = .word x → blockOf x = 0) :=
            tail _ (read v fit) (loaded v fit) trivial
          cases res <;> first | exact stopped .. | apply resumeLoad
          all_goals
            intro x eq
            cases eq <;> apply Nat.div_eq_of_lt
          all_goals exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (UInt64.toNat_lt _)
        exact fun _ => stopped ..
      case store ty ptr v al =>
        have write (addr : ∃ a, evalVal r 64 ptr = some a) : Transfer ⟨name, .store ty ptr v al⟩ r r :=
          ⟨addr, fun _ _ => rfl, fun h => (outside h).elim, by intro _ _ _ _ eq; cases eq⟩
        have stored : Valid r (advance a ⟨name, .store ty ptr v al⟩) := by
          have eq : advance a ⟨name, .store ty ptr v al⟩ = Reduced.advance a ⟨name, .store ty ptr v al⟩ := by
            cases name <;> rfl
          rw [eq]
          exact ⟨Reduced.update (st := ⟨name, .store ty ptr v al⟩) (t := r)
            h (fun _ _ => rfl) (fun _ _ => trivial), trivial⟩
        dsimp only
        split
        · have move := write (address_external (resolve := resolve) (ty := ty) (by assumption))
          intro res
          cases res <;> first | exact tail r move stored trivial | exact stopped ..
        · have move := write (address_external (resolve := resolve) (ty := ty) (by assumption))
          intro res
          cases res <;> first | exact tail r move stored trivial | exact stopped ..
        · exact fun _ => stopped ..

/-- Discharge a block against an arbitrary postcondition on each actual
jump. The continuation receives the executed instruction trace. -/
theorem within_block {fn : Fn} {b : Block} {r : Rt} {n : Nat}
    (cost : b.body.length < n)
    (go : ∀ t, Run r b.body t → ∀ l, finish t fn.ret b.term = some (.jump l) →
      ∀ dst, fn.blocks.find? (·.label == l) = some dst →
        Within (n - (b.body.length + 1)) (.running ⟨fn, dst, t.arrive b.label⟩)) :
    Within n (.running ⟨fn, b, r⟩) := by
  let k := n - (b.body.length + 1)
  have valid : Valid r ⟨[], none⟩ := ⟨fun _ => trivial, trivial⟩
  have h := block_effects (fn := fn) (p := b.label) (term := b.term)
    (body := b.body) (n := k) (g := none) valid trivial (fun t run _ _ => go t run)
  rwa [show k + b.body.length + 1 = n by unfold k; omega] at h

theorem block_run {fn : Fn} {p : String} {term : Term} {body : List Stmt}
    {r : Rt} {a : Reduced.State} {n : Nat} {g : Option Reduced.Test}
    (h : Valid r a) (hg : Reduced.Implies r g)
    (go : ∀ t, Run r body t → Holds t (body.foldl advance a).regs → Reduced.Implies t (lastTest a g body) →
      ∀ l, finish t fn.ret term = some (.jump l) → ∀ b,
      fn.blocks.find? (·.label == l) = some b →
        Within n (.running ⟨fn, b, t.arrive p⟩)) :
    Within (n + body.length + 1) (.running ⟨fn, ⟨p, body, term⟩, r⟩) :=
  block_effects h hg go

theorem block_sound {fn : Fn} {p : String} {term : Term} {body : List Stmt}
    {r : Rt} {a : Reduced.State} {n : Nat} {g : Option Reduced.Test}
    (h : Valid r a) (hg : Reduced.Implies r g)
    (go : ∀ t, Holds t (body.foldl advance a).regs → Reduced.Implies t (lastTest a g body) →
      ∀ l, finish t fn.ret term = some (.jump l) → ∀ b,
      fn.blocks.find? (·.label == l) = some b →
        Within n (.running ⟨fn, b, t.arrive p⟩)) :
    Within (n + body.length + 1) (.running ⟨fn, ⟨p, body, term⟩, r⟩) := by
  exact block_effects h hg (fun t _ => go t)

private def Covered (fn : Fn) (limit : Nat) (v : Visit) :=
  ∀ b, fn.blocks.find? (·.label == v.label) = some b →
    ∀ r, Holds r v.regs → Within (limit - v.spent) (.running ⟨fn, b, r.arrive v.pred⟩)

private theorem explore_sound {fn : Fn} {fuel peak limit : Nat} {pending : List Visit}
    (ok : explore fn fuel peak pending = some limit) :
    peak ≤ limit ∧ ∀ v ∈ pending, Covered fn limit v := by
  induction fuel generalizing pending peak with
  | zero =>
    cases pending <;> simp [explore] at ok
    simp [ok]
  | succ fuel ih =>
    cases pending with
    | nil => simp [explore] at ok; simp [ok]
    | cons v rest =>
      rw [explore] at ok
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
      obtain ⟨b, found, nextOK⟩ := ok
      obtain ⟨le, all⟩ := ih nextOK
      obtain ⟨start, spent⟩ := Nat.max_le.mp le
      refine ⟨start, ?_⟩
      intro u mem
      rcases List.mem_cons.mp mem with rfl | old
      · intro blk hit r hr
        cases Option.some.inj (found.symm.trans hit)
        have valid : Valid (r.arrive u.pred) ⟨u.regs, some (.phi u.pred u.regs)⟩ := ⟨hr, rfl, hr⟩
        rw [show limit - u.spent = limit - cost u b + b.body.length + 1 by
          unfold cost at *; omega]
        apply block_sound (g := none) valid trivial
        · intro t holds _ l run blk hit
          have live := successors_sound holds run
          exact all ⟨b.label, l, _, cost u b⟩ (List.mem_append_left _
            (List.mem_map.mpr ⟨l, live, rfl⟩)) blk hit t holds
      · exact all u (List.mem_append_right _ old)

variable {p : Platform} {d : DeviceSpec} {bind : Binding} {c : CpuId}
  {s t : System p d} {l : Label} {n limit : Nat}

private theorem Within.internalBody {fn : Fn} {p : String} {term : Term}
    {body : List Stmt} {r t : Rt} (h : Within n (.running ⟨fn, ⟨p, body, term⟩, r⟩))
    (run : runInternal r body = some t) :
    Within n (.running ⟨fn, ⟨p, [], term⟩, t⟩) := by
  induction body generalizing r n with
  | nil => cases run; exact h
  | cons st rest ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      cases ok : internal r st.body <;> cases step : applyInstr r st.result st.body <;>
        simp [runInternal, ok, step, guard, failure] at run
      have one := h.1 (fun _ _ _ => none)
      simp only [next, ok, ↓reduceIte, step, after, resume] at one
      exact (ih one run).mono (Nat.le_succ _)

/-- On the private fragment a certified step budget is also sufficient
for any successful local replay. Faults need no successful replay. -/
theorem Within.replay {fn : Fn} {b : Block} {r : Rt} {label : String} {fuel : Nat}
    {res : Frame × Scalar} (h : Within n (.running ⟨fn, b, r⟩))
    (found : fn.blocks.find? (·.label == label) = some b)
    (run : runLocalFrame fn fuel r label = some res) :
    runLocalFrame fn n r label = some res := by
  induction fuel generalizing b r label n with
  | zero => contradiction
  | succ fuel ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      rw [Loop.run_succ] at run ⊢
      cases out : Loop.visit fn label r with
      | none => simp [out] at run
      | some v =>
        rw [out] at run
        cases v with
        | exit => exact run
        | goto dest nextRt =>
          change runLocalFrame fn fuel nextRt dest = some res at run
          cases destFound : fn.blocks.find? (·.label == dest) with
          | none => cases fuel <;> simp [runLocalFrame, destFound] at run
          | some dst =>
            cases ok : localTerm b.term <;> cases body : runInternal r b.body <;>
              simp [Loop.visit, found, ok, body, guard, failure, Option.bind_eq_some_iff] at out
            obtain ⟨exit, term, eq⟩ := out
            cases exit <;> simp at eq
            obtain ⟨rfl, rfl⟩ := eq
            have last := (h.internalBody body).1 (fun _ _ _ => none)
            simp only [next, ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, term,
              destFound, after] at last
            exact ih last destFound run

theorem decrease (run : SSA.selected bind c s l t) (h : Within n (s.cpus c).control) :
    ∃ m < n, Within m (t.cpus c).control := by
  cases run with
  | tau f x pc step | ret f x pc step =>
    rw [pc] at h
    cases n with
    | zero => contradiction
    | succ n =>
      have out := h.1 (Hardware.resolve bind s c)
      rw [step] at out
      exact ⟨n, Nat.lt_succ_self _, by simpa only [setControl, ↓reduceIte, after] using out⟩
  | vis u f req k res l pc step _ =>
    rw [pc] at h
    cases n with
    | zero => contradiction
    | succ n =>
      have out := h.1 (Hardware.resolve bind s c)
      rw [step] at out
      exact ⟨n, Nat.lt_succ_self _, by simpa only [setControl, ↓reduceIte] using out res⟩

theorem decreaseReturn (run : Dispatch.CallReturn c s l t) (h : Within n (s.cpus c).control) :
    ∃ m < n, Within m (t.cpus c).control := by
  cases run with
  | resume u f name a rest rt pc body external keeps =>
    rw [pc] at h
    cases n with
    | zero => contradiction
    | succ n =>
      refine ⟨n, Nat.lt_succ_self _, ?_⟩
      simpa only [setControl, ↓reduceIte] using h.2 name a rest rt body external keeps

private theorem budget {R : System p d × Nat → Label → System p d × Nat → Prop}
    {ran : System p d → Label → System p d → Prop}
    (split : ∀ a l z, R a l z →
      ((z.1.cpus c).control = (a.1.cpus c).control ∧ z.2 = a.2) ∨
        (ran a.1 l z.1 ∧ z.2 = a.2 + 1))
    (drop : ∀ s l t n, ran s l t → Within n (s.cpus c).control →
      ∃ m < n, Within m (t.cpus c).control)
    {a z : System p d × Nat} {tr : Trace} (path : InstSteps R a tr z)
    (h : Within n (a.1.cpus c).control) :
    ∃ m, Within m (z.1.cpus c).control ∧ z.2 + m ≤ a.2 + n := by
  induction path generalizing n with
  | refl => exact ⟨n, h, Nat.le_refl _⟩
  | step step _ ih =>
    rcases split _ _ _ step with ⟨eq, same⟩ | ⟨run, inc⟩
    · rw [← same]
      exact ih (by rwa [eq])
    · obtain ⟨k, lt, tail⟩ := drop _ _ _ _ run h
      obtain ⟨m, left, le⟩ := ih tail
      exact ⟨m, left, by omega⟩

def contract (p : Platform) (d : DeviceSpec) (bind : Binding) (c : CpuId)
    (limit : Nat) : Contract (DMA.platform (platform p) d) where
  pre s := Within limit (s.cpus c).control
  post s := ∃ n ≤ limit, Within n (s.cpus c).control ∧
    ∀ tr t k, InstSteps (StepBound.counted p d bind c) (s, 0) tr (t, k) →
      ∃ m, Within m (t.cpus c).control ∧ k + m ≤ n
  rely _ _ := True
  guarantee s t := ∀ n, Within n (s.cpus c).control → ∃ m ≤ n, Within m (t.cpus c).control
  traceSafe _ := True

/-- The selected CPU budget counts the caller's instructions. The precondition
quantifies over every continuation response, even when a direct call is visible. -/
def CallerBound (fn : Fn) (limit : Nat) : Prop :=
  ∀ (args : List Word) (rt : Rt), ∃ u, enter fn args rt = some u ∧
    ∀ (p : Platform) (d : DeviceSpec) (bind : Binding) (c : CpuId) (s : System p d),
      (s.cpus c).control = u →
      ContractSatisfied (Hardware.machine p d bind) s (contract p d bind c limit)

def Verified (fn : Fn) (limit : Nat) : Prop :=
  Cutpoint.internalBody fn = true ∧ CallerBound fn limit

/-- Structural locality of the loop bodies, independent of calls on
acyclic prefixes, suffixes and paths between components. -/
inductive Path (fn : Fn) : String → String → Prop where
  | refl (l : String) : Path fn l l
  | step {b : Block} {l dst : String} : b ∈ fn.blocks → l ∈ SSA.targets b.term →
      Path fn l dst → Path fn b.label dst

def LocalCycles (fn : Fn) : Prop :=
  ∀ b ∈ fn.blocks, ∀ l ∈ SSA.targets b.term, Path fn l b.label →
    Cutpoint.internalBody {fn with blocks := [b]} = true

/-- Edges cannot increase the component number. Every edge leaving a
block with an external effect call must strictly decrease it. -/
def checkCycles (fn : Fn) (levels : List (String × Nat)) : Bool :=
  let level := fun l => (levels.lookup l).getD 0
  fn.blocks.all fun b =>
    (SSA.targets b.term).all fun l =>
      decide (level l ≤ level b.label) &&
        (decide (level l < level b.label) || Cutpoint.internalBody {fn with blocks := [b]})

theorem localCycles_of_check {fn : Fn} {levels : List (String × Nat)}
    (ok : checkCycles fn levels = true) : LocalCycles fn := by
  let level := fun l => (levels.lookup l).getD 0
  have edge : ∀ b ∈ fn.blocks, ∀ l ∈ SSA.targets b.term,
      level l ≤ level b.label ∧ (level l < level b.label ∨
        Cutpoint.internalBody {fn with blocks := [b]} = true) := by
    simpa only [checkCycles, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq] using ok
  have mono {src dst} (path : Path fn src dst) : level dst ≤ level src := by
    induction path with
    | refl => exact Nat.le_refl _
    | step mem out _ ih => exact Nat.le_trans ih (edge _ mem _ out).1
  intro b mem l out back
  exact (edge b mem l out).2.resolve_left (Nat.not_lt.mpr (mono back))

/-- Only named calls can actually resume in the effect semantics. -/
def directBody (fn : Fn) : Bool :=
  fn.blocks.all fun b => localTerm b.term && b.body.all fun st =>
    match st.body with
    | .call c => match c.callee with | .fn _ => true | _ => false
    | .extram .. => false
    | _ => true

def Responding (fn : Fn) (limit : Nat) : Prop :=
  directBody fn = true ∧ CallerBound fn limit ∧
    ∀ args rt, ∃ u, enter fn args rt = some u ∧ Within limit u

theorem caller_of_within {fn : Fn}
    {b : Block} (found : fn.blocks.find? (·.label == "entry") = some b)
    (within : ∀ args rt, Within limit (.running ⟨fn, b, entryState fn args rt⟩)) :
    CallerBound fn limit := by
  intro args rt
  let u := Control.running ⟨fn, b, entryState fn args rt⟩
  refine ⟨u, by simp [u, enter, found], ?_⟩
  intro p d bind c init pc
  have start : Within limit (init.cpus c).control := pc.symm ▸ within args rt
  have noninc : ∀ (s : System p d) l t, (Hardware.machine p d bind).step s l t →
      ∀ n, Within n (s.cpus c).control → ∃ m ≤ n, Within m (t.cpus c).control := by
    intro s l t step n h
    rcases SSA.frame step c with same | run
    · exact ⟨n, Nat.le_refl _, by rwa [same]⟩
    obtain ⟨m, lt, left⟩ := decrease run h
    exact ⟨m, Nat.le_of_lt lt, left⟩
  refine ⟨start, fun s l t _ step => noninc s l t step, ?_, fun _ _ _ => trivial⟩
  intro s reach
  have inv : ∃ n ≤ limit, Within n (s.cpus c).control := by
    refine Reachable.invariant_induction (Inv := fun s => ∃ n ≤ limit, Within n (s.cpus c).control)
      ⟨limit, Nat.le_refl _, start⟩ ?_ s reach
    rintro _ _ _ ⟨n, le, left⟩ run
    obtain ⟨m, drop, after⟩ := noninc _ _ _ run n left
    exact ⟨m, Nat.le_trans drop le, after⟩
  obtain ⟨n, le, left⟩ := inv
  refine ⟨n, le, left, fun tr t k path => ?_⟩
  simpa using budget (ran := SSA.selected bind c) (fun _ _ _ h => h.2) (fun _ _ _ _ => decrease) path left

/-- Local terminators and no projection of unavailable values. Calls are
allowed, unlike `Cutpoint.internalBody`. -/
def returningBody (fn : Fn) : Bool :=
  fn.blocks.all fun block => localTerm block.term && block.body.all fun st =>
    match st.body with
    | .extram .. => false
    | _ => true

def returningContract (p : Platform) (d : DeviceSpec) (bind : Binding) (c : CpuId)
    (limit : Nat) : Contract (DMA.platform (platform p) d) where
  pre s := Within limit (s.cpus c).control
  post s := ∃ n ≤ limit, Within n (s.cpus c).control ∧
    ∀ tr t k, InstSteps (StepBound.countedReturning p d bind c) (s, 0) tr (t, k) →
      ∃ m, Within m (t.cpus c).control ∧ k + m ≤ n
  rely _ _ := True
  guarantee s t := ∀ n, Within n (s.cpus c).control → ∃ m ≤ n, Within m (t.cpus c).control
  traceSafe _ := True

/-- `Verified` on the machine where calls may return. Each return counts as
one step. Callee steps and the fact that a call returns are not claimed. -/
def VerifiedReturning (fn : Fn) (limit : Nat) : Prop :=
  returningBody fn = true ∧
  ∀ (args : List Word) (rt : Rt), ∃ u, enter fn args rt = some u ∧
    ∀ (p : Platform) (d : DeviceSpec) (bind : Binding) (c : CpuId) (s : System p d),
      (s.cpus c).control = u →
      ContractSatisfied (Dispatch.returning p d bind c) s (returningContract p d bind c limit)

theorem verifiedReturning_of_within {fn : Fn} (inside : returningBody fn = true)
    {b : Block} (found : fn.blocks.find? (·.label == "entry") = some b)
    (within : ∀ args rt, Within limit (.running ⟨fn, b, entryState fn args rt⟩)) :
    VerifiedReturning fn limit := by
  refine ⟨inside, ?_⟩
  intro args rt
  let u := Control.running ⟨fn, b, entryState fn args rt⟩
  refine ⟨u, by simp [u, enter, found], ?_⟩
  intro p d bind c init pc
  have start : Within limit (init.cpus c).control := pc.symm ▸ within args rt
  have noninc : ∀ (s : System p d) l t, (Dispatch.returning p d bind c).step s l t →
      ∀ n, Within n (s.cpus c).control → ∃ m ≤ n, Within m (t.cpus c).control := by
    intro s l t step n h
    rcases step with step | step
    · rcases SSA.frame step c with same | run
      · exact ⟨n, Nat.le_refl _, by rwa [same]⟩
      obtain ⟨m, lt, left⟩ := decrease run h
      exact ⟨m, Nat.le_of_lt lt, left⟩
    · obtain ⟨m, lt, left⟩ := decreaseReturn step h
      exact ⟨m, Nat.le_of_lt lt, left⟩
  refine ⟨start, fun s l t _ step => noninc s l t step, ?_, fun _ _ _ => trivial⟩
  intro s reach
  have inv : ∃ n ≤ limit, Within n (s.cpus c).control := by
    refine Reachable.invariant_induction (Inv := fun s => ∃ n ≤ limit, Within n (s.cpus c).control)
      ⟨limit, Nat.le_refl _, start⟩ ?_ s reach
    rintro _ _ _ ⟨n, le, left⟩ run
    obtain ⟨m, drop, after⟩ := noninc _ _ _ run n left
    exact ⟨m, Nat.le_trans drop le, after⟩
  obtain ⟨n, le, left⟩ := inv
  refine ⟨n, le, left, fun tr t k path => ?_⟩
  have drop : ∀ (s : System p d) l t n, StepBound.own bind c s l t →
      Within n (s.cpus c).control → ∃ m < n, Within m (t.cpus c).control :=
    fun _ _ _ _ run => run.elim decrease decreaseReturn
  simpa using budget (ran := StepBound.own bind c) (fun _ _ _ h => h.2) drop path left

/-- Every counted prefix, including returns from calls, fits the bound. -/
theorem VerifiedReturning.bound {fn : Fn} {args : List Word} {rt : Rt} {tr : Trace}
    (proof : VerifiedReturning fn limit) (entry : enter fn args rt = some (s.cpus c).control)
    (path : InstSteps (StepBound.countedReturning p d bind c) (s, 0) tr (t, n)) : n ≤ limit := by
  obtain ⟨u, start, sat⟩ := proof.2 args rt
  have h := sat p d bind c s (Option.some.inj (entry.symm.trans start))
  obtain ⟨k, le, _, post⟩ := h.reachPost s (.refl s)
  obtain ⟨m, _, total⟩ := post tr t n path
  omega

theorem verified_of_within {fn : Fn} (inside : Cutpoint.internalBody fn = true)
    {b : Block} (found : fn.blocks.find? (·.label == "entry") = some b)
    (within : ∀ args rt, Within limit (.running ⟨fn, b, entryState fn args rt⟩)) :
    Verified fn limit :=
  ⟨inside, caller_of_within found within⟩

theorem verified {fn : Fn} {fuel : Nat} (ok : bound fn fuel = some limit) :
    Verified fn limit := by
  unfold bound at ok
  split at ok <;> try contradiction
  rename_i inside
  cases found : fn.blocks.find? (·.label == "entry") with
  | none => cases fuel <;> simp [explore, initial, found] at ok
  | some b =>
    apply verified_of_within inside found
    intro args rt
    exact (explore_sound ok).2 initial List.mem_cons_self b found
      (entryState fn args rt) (fun _ => trivial)

/-- A control-preserving interleaving cannot hide a selected step. -/
theorem counted_iff {init : System p d} {m : Nat}
    (sat : ContractSatisfied (Hardware.machine p d bind) init (contract p d bind c limit))
    (reach : Reachable (Hardware.machine p d bind) init s)
    (step : StepBound.counted p d bind c (s, n) l (t, m)) :
    m = n + 1 ↔ SSA.selected bind c s l t := by
  rcases step.2 with ⟨same, eq⟩ | ⟨run, inc⟩
  · change (t.cpus c).control = (s.cpus c).control at same
    change m = n at eq
    refine ⟨fun _ => by omega, fun run => ?_⟩
    obtain ⟨k, _, left, _⟩ := sat.reachPost s reach
    suffices ∀ j, Within j (s.cpus c).control → False from (this k left).elim
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro h
      obtain ⟨u, lt, tail⟩ := decrease run h
      exact ih u lt (same ▸ tail)
  exact ⟨fun _ => run, fun _ => inc⟩

theorem Verified.bound {fn : Fn} {args : List Word} {rt : Rt} {tr : Trace}
    (proof : Verified fn limit) (entry : enter fn args rt = some (s.cpus c).control)
    (path : InstSteps (StepBound.counted p d bind c) (s, 0) tr (t, n)) : n ≤ limit := by
  obtain ⟨u, start, sat⟩ := proof.2 args rt
  have h := sat p d bind c s (Option.some.inj (entry.symm.trans start))
  obtain ⟨k, le, _, post⟩ := h.reachPost s (.refl s)
  obtain ⟨m, _, total⟩ := post tr t n path
  omega

namespace Direct

/-- One instruction of an effect frame. A named call cannot take a shortcut
through the ordinary response rule. -/
inductive Local : Control → Control → Prop where
  | tau {f x} (resolve) : next resolve f = .tau x → Local (.running f) x
  | ret {f v} (resolve) : next resolve f = .ret v → Local (.running f) (.halted v)
  | effect {f req k} (resolve res) : next resolve f = .vis req k →
      (∀ name, req ≠ .call name) → Local (.running f) (k res)

inductive Steps : Control → Nat → Control → Prop where
  | stop (x) : Steps x 0 x
  | step {x y z n} : Local x y → Steps y n z → Steps x (n+1) z

theorem Local.drop {x y n} (step : Local x y) (h : Within n x) :
    ∃ m, n = m+1 ∧ Within m y := by
  cases step with
  | tau addr eq | ret addr eq | effect addr _ eq _ =>
    cases n with
    | zero => contradiction
    | succ n =>
      have a := h.1 addr
      rw [eq] at a
      exact ⟨n, rfl, by first | exact a | exact a _⟩

theorem Steps.bound {x y n m} (path : Steps x n y) (h : Within m x) : n ≤ m := by
  induction path generalizing m with
  | stop => exact Nat.zero_le _
  | step step _ ih =>
    obtain ⟨_, rfl, left⟩ := step.drop h
    exact Nat.succ_le_succ (ih left)

/-- The callee runs with arbitrary inputs. Its actual return crosses the
effect interface. Include prefixes that end inside the callee, before pop. -/
inductive Prefix (leaf : Fn) : Control → Nat → Prop where
  | stop (x) : Prefix leaf x 0
  | step {x y n} : Local x y → Prefix leaf y n → Prefix leaf x (n+1)
  | push {f k args rt x y m} (addr) :
      next addr f = .vis (.call leaf.name) k → enter leaf args rt = some x →
      Steps x m y → Prefix leaf (.running f) (m+1)
  | pop {f k args rt x v m n res} (addr) :
      next addr f = .vis (.call leaf.name) k → enter leaf args rt = some x →
      Steps x m (.halted v) →
      (res = .unit ∨ res = match v with
        | .word w => EffectResponse.word w.toUInt64
        | .poison => .poison) →
      Prefix leaf (k res) n → Prefix leaf (.running f) (m+2+n)

/-- A used result needs one integer type at the call and the callee, no wider
than an effect reply's word. Pointer and aggregate returns share a default call
type here, so they are rejected. A discarded result has no value to transport. -/
def returns (leaf : Fn) (result : Option String) (c : Call) : Bool :=
  result.isNone || match leaf.ret, c.ret with
    | .i b, some (.i b') => b == b' && decide (b ≤ 64)
    | _, _ => false

def boundTo (fn leaf : Fn) : Bool :=
  fn.blocks.all fun b => b.body.all fun st => match st.body with
    | .call a => localCall a || match a.callee with
      | .fn name => name == leaf.name && returns leaf st.result a
      | _ => false
    | _ => true


/-- An admitted reply resumes the caller with the callee's word unchanged. -/
theorem resume_word {leaf : Fn} {f : Frame} (resolve) {name n c rest w b}
    (body : f.block.body = ⟨some name, .call c⟩ :: rest) (callee : c.callee = .fn n)
    (external : localCall c = false) (ok : returns leaf (some name) c = true)
    (ty : leaf.ret = .i b) (fits : w < 2 ^ b) :
    ∃ k, next resolve f = .vis (.call n) k ∧
      k (.word w.toUInt64) = resume f rest (f.rt.bindResult (some name) (.word w)) := by
  obtain ⟨ret, wide⟩ : c.ret = some (.i b) ∧ b ≤ 64 := by
    simp only [returns, Option.isNone_some, Bool.false_or, ty] at ok
    cases h : c.ret with
    | none => simp [h] at ok
    | some t =>
      cases t <;> simp [h] at ok
      obtain ⟨rfl, wide⟩ := ok
      exact ⟨rfl, wide⟩
  have word : w < UInt64.size :=
    Nat.lt_of_lt_of_le fits (Nat.pow_le_pow_right (by decide) wide)
  have exactWord : w.toUInt64.toNat = w := UInt64.toNat_ofNat_of_lt' word
  have same : maskU b w = w := Nat.mod_eq_of_lt fits
  simp only [next, body, internal, external, callee, ret, Bool.false_eq_true, ↓reduceIte]
  exact ⟨_, rfl, by simp only [Ty.bits, exactWord, same]⟩

def Entry (leaf : Fn) (limit : Nat) :=
  ∀ args rt, ∃ x, enter leaf args rt = some x ∧ Within limit x

theorem Prefix.bound {leaf : Fn} {x n m cost} (path : Prefix leaf x n)
    (callee : Entry leaf cost) (h : Within m x) : n ≤ m * (cost+2) := by
  induction path generalizing m with
  | stop => exact Nat.zero_le _
  | step step _ ih =>
    obtain ⟨_, rfl, left⟩ := step.drop h
    rw [Nat.succ_mul]
    have := ih left
    omega
  | push addr eq start run =>
    obtain ⟨_, entry, init⟩ := callee _ _
    cases Option.some.inj (start.symm.trans entry)
    have := run.bound init
    cases m with
    | zero => contradiction
    | succ m => rw [Nat.succ_mul]; omega
  | pop addr eq start run _ _ ih =>
    obtain ⟨_, entry, init⟩ := callee _ _
    cases Option.some.inj (start.symm.trans entry)
    have := run.bound init
    cases m with
    | zero => contradiction
    | succ m =>
      have out := h.1 addr
      rw [eq] at out
      have tail := ih (out _)
      rw [Nat.succ_mul]
      omega

def Verified (fn leaf : Fn) (limit : Nat) :=
  directBody fn = true ∧ boundTo fn leaf = true ∧ Cutpoint.internalBody leaf = true ∧
    ∀ args rt, ∃ x, enter fn args rt = some x ∧ ∀ n, Prefix leaf x n → n ≤ limit

theorem verified {fn leaf : Fn} {limit cost : Nat} (caller : Responding fn limit)
    (binds : boundTo fn leaf = true) (inside : Cutpoint.internalBody leaf = true)
    (callee : Entry leaf cost) : Verified fn leaf (limit * (cost+2)) := by
  refine ⟨caller.1, binds, inside, fun args rt => ?_⟩
  obtain ⟨x, start, init⟩ := caller.2.2 args rt
  exact ⟨x, start, fun _ path => path.bound callee init⟩


/- Two possible direct targets. Each invocation picks its checked body by name.
The caller can alternate between targets arbitrarily, even on a back edge. -/
namespace Pair

def binds (fn a b : Fn) : Bool :=
  a.name != b.name && fn.blocks.all fun block => block.body.all fun st =>
    match st.body with
    | .call c => localCall c || match c.callee with
      | .fn name => (name == a.name && returns a st.result c) ||
                    (name == b.name && returns b st.result c)
      | _ => false
    | _ => true

inductive Trace (a b : Fn) : Control → Nat → Prop where
  | stop (x) : Trace a b x 0
  | step {x y n} : Local x y → Trace a b y n → Trace a b x (n+1)
  | push {f k args rt x y m leaf} (addr) : (leaf = a ∨ leaf = b) →
      next addr f = .vis (.call leaf.name) k → enter leaf args rt = some x →
      Steps x m y → Trace a b (.running f) (m+1)
  | pop {f k args rt x v m n res leaf} (addr) : (leaf = a ∨ leaf = b) →
      next addr f = .vis (.call leaf.name) k → enter leaf args rt = some x →
      Steps x m (.halted v) →
      (res = .unit ∨ res = match v with
        | .word w => EffectResponse.word w.toUInt64
        | .poison => .poison) →
      Trace a b (k res) n → Trace a b (.running f) (m+2+n)

private theorem bound {a b : Fn} {x n m u v} (path : Trace a b x n)
    (left : Entry a u) (right : Entry b v) (h : Within m x) : n ≤ m * (max u v + 2) := by
  have cost {leaf : Fn} {args rt x y t} (target : leaf = a ∨ leaf = b)
      (start : enter leaf args rt = some x) (run : Steps x t y) : t ≤ max u v := by
    rcases target with rfl | rfl
    · obtain ⟨_, entry, init⟩ := left args rt
      cases Option.some.inj (start.symm.trans entry)
      exact Nat.le_trans (run.bound init) (Nat.le_max_left ..)
    · obtain ⟨_, entry, init⟩ := right args rt
      cases Option.some.inj (start.symm.trans entry)
      exact Nat.le_trans (run.bound init) (Nat.le_max_right ..)
  induction path generalizing m with
  | stop => exact Nat.zero_le _
  | step step _ ih =>
    obtain ⟨_, rfl, rest⟩ := step.drop h
    rw [Nat.succ_mul]
    have := ih rest
    omega
  | push addr target eq start run =>
    have := cost target start run
    cases m with
    | zero => contradiction
    | succ m => rw [Nat.succ_mul]; omega
  | pop addr target eq start run _ _ ih =>
    have := cost target start run
    cases m with
    | zero => contradiction
    | succ m =>
      have out := h.1 addr
      rw [eq] at out
      have tail := ih (out _)
      rw [Nat.succ_mul]
      omega

def Verified (fn a b : Fn) (limit : Nat) :=
  directBody fn = true ∧ binds fn a b = true ∧ Cutpoint.internalBody a = true ∧
    Cutpoint.internalBody b = true ∧
    ∀ args rt, ∃ x, enter fn args rt = some x ∧ ∀ n, Trace a b x n → n ≤ limit

theorem verified {fn a b : Fn} {limit u v : Nat} (caller : Responding fn limit)
    (names : binds fn a b = true) (ia : Cutpoint.internalBody a = true)
    (ib : Cutpoint.internalBody b = true) (left : Entry a u) (right : Entry b v) :
    Verified fn a b (limit * (max u v + 2)) := by
  refine ⟨caller.1, names, ia, ib, fun args rt => ?_⟩
  obtain ⟨x, start, init⟩ := caller.2.2 args rt
  exact ⟨x, start, fun _ path => bound path left right init⟩

end Pair

end Direct
end Solver.Certificate.LoopBound
