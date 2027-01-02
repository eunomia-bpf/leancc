import Solver.Llvm.Symbolic

/-!
# Call summaries for LLVM executions

A caller is verified against a *contract* for each function it calls, and each
body is verified once against the contracts of its callees.  Composing the two
yields an execution in which every call runs the callee body.

* `Wp` is the weakest precondition of a function body, parameterized by a
  predicate transformer `Calls` that interprets non-intrinsic direct calls.
* `assume` interprets a call by its contract (the rely side).
* `linked` interprets a call by executing the callee, to a bounded call depth.
* `composition` discharges assumed contracts by the callee bodies.  A
  well-founded measure permits direct and mutual recursion.
* `Wp.machine` turns a verified caller into a path of `Effect.machine`.

A private body cannot access caller memory (`Effect.internal` rejects such
accesses), so a callee contributes only its return value.  Callees that access
shared memory or devices are outside this rule.  `Effect.machine` has no call
stack: `answer` answers a call with one atomic handler step, and refining that
step into a stack of frames remains a linking obligation.
-/
namespace Klean.Llvm.Symbolic.Call
open Effect Solver.Core

/-- Interpretation of a call: `calls name args post` holds when the call
returns, and every possible return value satisfies `post`. -/
abbrev Calls := String → List Word → (Scalar → Prop) → Prop

def Calls.Mono (calls : Calls) : Prop :=
  ∀ n a (K K' : Scalar → Prop), (∀ v, K v → K' v) → calls n a K → calls n a K'

/-- The direct calls which need a summary. Recognized intrinsics execute in
place. -/
def site : Instr → Option (String × Call)
  | .call c =>
    match c.callee, localCall c, memCall c with
    | .fn n, false, none => some (n, c)
    | _, _, _ => none
  | _ => none

/-- Evaluate the actual arguments at the widths of the formal parameters. -/
def argWords (r : Rt) (g : Fn) (actuals : List Val) : Option (List Word) :=
  if actuals.length = g.params.length then
    (g.params.zip actuals).mapM fun p => evalVal r p.1.2.bits p.2
  else none

/-- Bind a returned value. The value must fit the declared return type. -/
def receive (r : Rt) (name : Option String) (ret : Option Ty) (v : Scalar) : Option Rt :=
  match ret, v with
  | none, _ => some r
  | some _, .poison => some (r.bindResult name .poison)
  | some t, .word x =>
    if x < 2 ^ t.bits ∧ t.bits ≤ 64 then some (r.bindResult name (.word x)) else none

variable (prog : String → Option Fn) (calls : Calls)

/-- Weakest precondition of a straight-line instruction list. -/
def Body : Rt → List Stmt → (Rt → Prop) → Prop
  | r, [], Q => Q r
  | r, st :: rest, Q =>
    match site st.body with
    | some (n, c) => ∃ g args, prog n = some g ∧ argWords r g c.args = some args ∧
        (c.ret.getD .void).bits = g.ret.bits ∧
        calls n args (fun v => ∃ t, receive r st.result c.ret v = some t ∧ Body t rest Q)
    | none => internal r st.body = true ∧
        ∃ t, applyInstr r st.result st.body = some t ∧ Body t rest Q

/-- Weakest precondition of a function from a block, with a block budget.
The postcondition sees the private frame immediately before the return. -/
def Wp (f : Fn) : Nat → Rt → String → (Rt → Scalar → Prop) → Prop
  | 0, _, _, _ => False
  | fuel + 1, r, label, Q =>
    ∃ blk, f.blocks.find? (fun b => b.label == label) = some blk ∧ localTerm blk.term = true ∧
      Body prog calls r blk.body fun t =>
        ∃ out, finish t f.ret blk.term = some out ∧
          match out with
          | .done v => Q t v
          | .jump dest => Wp f fuel (t.arrive blk.label) dest Q

variable {prog calls}

theorem Body.mono {calls' : Calls} (mono : calls'.Mono)
    (imp : ∀ n a K, calls n a K → calls' n a K) {body : List Stmt} :
    ∀ {r : Rt} {Q Q' : Rt → Prop}, (∀ t, Q t → Q' t) →
      Body prog calls r body Q → Body prog calls' r body Q' := by
  induction body with
  | nil => intro r Q Q' h ok; exact h _ ok
  | cons st rest ih =>
    intro r Q Q' h ok
    simp only [Body] at ok ⊢
    split at ok
    · obtain ⟨g, args, found, passed, width, ret⟩ := ok
      exact ⟨g, args, found, passed, width, mono _ _ _ _
        (fun v ⟨t, got, tail⟩ => ⟨t, got, ih h tail⟩) (imp _ _ _ ret)⟩
    · obtain ⟨priv, t, step, tail⟩ := ok
      exact ⟨priv, t, step, ih h tail⟩

theorem Wp.mono {calls' : Calls} (mono : calls'.Mono)
    (imp : ∀ n a K, calls n a K → calls' n a K) {f : Fn} {Q Q' : Rt → Scalar → Prop}
    (post : ∀ t v, Q t v → Q' t v) :
    ∀ {fuel : Nat} {r : Rt} {label : String},
      Wp prog calls f fuel r label Q → Wp prog calls' f fuel r label Q' := by
  intro fuel
  induction fuel with
  | zero => intro r label ok; exact ok.elim
  | succ fuel ih =>
    intro r label ⟨blk, found, term, body⟩
    refine ⟨blk, found, term, Body.mono mono imp (fun t ⟨out, fin, k⟩ => ⟨out, fin, ?_⟩) body⟩
    cases out with
    | done v => exact post _ _ k
    | jump dest => exact ih k

/-- A call-free replay, such as one leaf of a symbolic decision tree,
establishes the precondition under every interpretation of calls. -/
theorem Body.of_run {body : List Stmt} :
    ∀ {r t : Rt} {Q : Rt → Prop}, runInternal r body = some t → Q t →
      Body prog calls r body Q := by
  induction body with
  | nil => intro r t Q run h; cases run; exact h
  | cons st rest ih =>
    intro r t Q run h
    simp only [runInternal, Option.bind_eq_bind, Option.bind_eq_some_iff] at run
    obtain ⟨_, checked, u, step, tail⟩ := run
    have priv : internal r st.body = true := by
      cases e : internal r st.body
      · simp [guard, e, failure] at checked
      · rfl
    have direct : site st.body = none := by
      cases e : st.body with
      | call c =>
        rw [e] at priv
        simp only [internal, Bool.or_eq_true] at priv
        rcases priv with known | owned
        · cases target : c.callee <;> simp [site, target, known]
        · cases bytes : memCall c with
          | none => simp [privateMem, bytes] at owned
          | some m => cases target : c.callee <;> cases plain : localCall c <;>
              simp [site, target, plain, bytes]
      | _ => rfl
    simp only [Body, direct]
    exact ⟨priv, u, step, ih tail h⟩

theorem Wp.of_run {f : Fn} {Q : Rt → Scalar → Prop} {frame : Frame} {v : Scalar} :
    ∀ {fuel : Nat} {r : Rt} {label : String},
      runLocalFrame f fuel r label = some (frame, v) → Q frame.rt v →
        Wp prog calls f fuel r label Q := by
  intro fuel
  induction fuel with
  | zero => intro r label run; contradiction
  | succ fuel ih =>
    intro r label run post
    simp only [runLocalFrame, Option.bind_eq_bind, Option.bind_eq_some_iff] at run
    obtain ⟨blk, found, _, checked, t, body, out, fin, tail⟩ := run
    have term : localTerm blk.term = true := by
      cases e : localTerm blk.term
      · simp [guard, e, failure] at checked
      · rfl
    refine ⟨blk, found, term, Body.of_run body ⟨out, fin, ?_⟩⟩
    cases out with
    | done x => cases tail; exact post
    | jump dest => exact ih tail post

/-! ## Contracts and their discharge -/

structure Contract where
  pre : List Word → Prop
  post : List Word → Scalar → Prop

abbrev Contracts := String → Option Contract

/-- Rely on contracts for the calls whose measure is allowed. Nothing is
assumed about how a callee chooses among the values its contract allows. -/
def assumeWhen (C : Contracts) (allow : String → List Word → Prop) : Calls :=
  fun n a K => ∃ c, C n = some c ∧ allow n a ∧ c.pre a ∧ ∀ v, c.post a v → K v

def assume (C : Contracts) : Calls := assumeWhen C fun _ _ => True

theorem assumeWhen_mono (C : Contracts) (allow : String → List Word → Prop) :
    (assumeWhen C allow).Mono :=
  fun _ _ _ _ imp ⟨c, found, ok, pre, post⟩ =>
    ⟨c, found, ok, pre, fun v h => imp v (post v h)⟩

variable (prog)

/-- Execute callee bodies to the given call depth. `init` chooses the
private memory and freeze values of each invocation. -/
def linked (init : String → List Word → Rt) : Nat → Calls
  | 0 => fun _ _ _ => False
  | depth + 1 => fun n a K =>
    ∃ g fuel, prog n = some g ∧
      Wp prog (linked init depth) g fuel (entryState g a (init n a)) "entry" (fun _ v => K v)

variable {prog} {init : String → List Word → Rt}

theorem linked_mono (depth : Nat) : (linked prog init depth).Mono := by
  induction depth with
  | zero => exact fun _ _ _ _ _ h => h.elim
  | succ depth ih =>
    intro n a K K' imp ⟨g, fuel, found, ok⟩
    exact ⟨g, fuel, found, Wp.mono ih (fun _ _ _ h => h) (fun _ v => imp v) ok⟩

theorem linked_succ {depth : Nat} : ∀ {n a K},
    linked prog init depth n a K → linked prog init (depth + 1) n a K := by
  induction depth with
  | zero => intro n a K h; exact h.elim
  | succ depth ih =>
    intro n a K ⟨g, fuel, found, ok⟩
    exact ⟨g, fuel, found,
      Wp.mono (linked_mono (depth + 1)) (fun _ _ _ h => ih h) (fun _ _ h => h) ok⟩

theorem linked_le {d e : Nat} (le : d ≤ e) {n a K} (ok : linked prog init d n a K) :
    linked prog init e n a K := by
  induction le with
  | refl => exact ok
  | step _ ih => exact linked_succ ih

/-- Every call has one concrete result. A contract alone does not; executing
a body does, because `applyInstr` is a function. -/
def Exact (calls : Calls) : Prop := ∀ n a K, calls n a K → ∃ v, K v ∧ calls n a (· = v)

theorem Body.result (exact_calls : Exact calls) (mono : calls.Mono) {body : List Stmt} :
    ∀ {r : Rt} {Q : Rt → Prop}, Body prog calls r body Q →
      ∃ t, Q t ∧ Body prog calls r body (· = t) := by
  induction body with
  | nil => intro r Q ok; exact ⟨r, ok, rfl⟩
  | cons st rest ih =>
    intro r Q ok
    simp only [Body] at ok ⊢
    split at ok
    · obtain ⟨g, args, found, passed, width, ret⟩ := ok
      obtain ⟨v, ⟨t, got, tail⟩, call⟩ := exact_calls _ _ _ ret
      obtain ⟨u, q, tail⟩ := ih tail
      refine ⟨u, q, g, args, found, passed, width, mono _ _ _ _ ?_ call⟩
      intro w eq
      subst w
      exact ⟨t, got, tail⟩
    · obtain ⟨priv, t, step, tail⟩ := ok
      obtain ⟨u, q, tail⟩ := ih tail
      exact ⟨u, q, priv, t, step, tail⟩

theorem Wp.result (exact_calls : Exact calls) (mono : calls.Mono) {f : Fn}
    {Q : Rt → Scalar → Prop} :
    ∀ {fuel : Nat} {r : Rt} {label : String}, Wp prog calls f fuel r label Q →
      ∃ v, (∃ t, Q t v) ∧ Wp prog calls f fuel r label (fun _ w => w = v) := by
  intro fuel
  induction fuel with
  | zero => intro r label ok; exact ok.elim
  | succ fuel ih =>
    intro r label ⟨blk, found, term, body⟩
    obtain ⟨t, ⟨out, fin, k⟩, body⟩ := Body.result exact_calls mono body
    cases out with
    | done v =>
      refine ⟨v, ⟨t, k⟩, blk, found, term, Body.mono mono (fun _ _ _ h => h) ?_ body⟩
      intro u eq
      subst u
      exact ⟨_, fin, rfl⟩
    | jump dest =>
      obtain ⟨v, q, k⟩ := ih k
      refine ⟨v, q, blk, found, term, Body.mono mono (fun _ _ _ h => h) ?_ body⟩
      intro u eq
      subst u
      exact ⟨_, fin, k⟩

theorem linked_exact (depth : Nat) : Exact (linked prog init depth) := by
  induction depth with
  | zero => exact fun _ _ _ h => h.elim
  | succ depth ih =>
    intro n a K ⟨g, fuel, found, ok⟩
    obtain ⟨v, ⟨_, q⟩, ok⟩ := Wp.result ih (linked_mono depth) ok
    exact ⟨v, q, g, fuel, found, ok⟩

/-- Replace an interpretation of calls by a family indexed by depth, when
every call has one concrete result which the family reaches. A finite
execution then needs only one depth, even if a contract allows many values. -/
theorem Body.bounded {family : Nat → Calls} (mono : ∀ d, (family d).Mono)
    (le : ∀ d e, d ≤ e → ∀ n a K, family d n a K → family e n a K)
    (reach : ∀ n a K, calls n a K → ∃ d v, K v ∧ family d n a (· = v))
    {body : List Stmt} :
    ∀ {r : Rt} {Q : Rt → Prop} {R : Nat → Rt → Prop},
      (∀ d e, d ≤ e → ∀ t, R d t → R e t) → (∀ t, Q t → ∃ d, R d t) →
      Body prog calls r body Q → ∃ d, Body prog (family d) r body (R d) := by
  induction body with
  | nil => intro r Q R _ next ok; exact next _ ok
  | cons st rest ih =>
    intro r Q R up next ok
    simp only [Body] at ok ⊢
    split at ok
    · obtain ⟨g, args, found, passed, width, ret⟩ := ok
      obtain ⟨d, v, ⟨t, got, tail⟩, call⟩ := reach _ _ _ ret
      obtain ⟨e, tail⟩ := ih up next tail
      refine ⟨max d e, g, args, found, passed, width, mono _ _ _ _ _ ?_
        (le d _ (Nat.le_max_left d e) _ _ _ call)⟩
      intro w eq
      subst w
      exact ⟨t, got, Body.mono (mono _) (le e _ (Nat.le_max_right d e))
        (up e _ (Nat.le_max_right d e)) tail⟩
    · obtain ⟨priv, t, step, tail⟩ := ok
      obtain ⟨d, tail⟩ := ih up next tail
      exact ⟨d, priv, t, step, tail⟩

theorem Wp.bounded {family : Nat → Calls} (mono : ∀ d, (family d).Mono)
    (le : ∀ d e, d ≤ e → ∀ n a K, family d n a K → family e n a K)
    (reach : ∀ n a K, calls n a K → ∃ d v, K v ∧ family d n a (· = v))
    {f : Fn} {Q : Rt → Scalar → Prop} :
    ∀ {fuel : Nat} {r : Rt} {label : String}, Wp prog calls f fuel r label Q →
      ∃ d, Wp prog (family d) f fuel r label Q := by
  intro fuel
  induction fuel with
  | zero => intro r label ok; exact ok.elim
  | succ fuel ih =>
    intro r label ⟨blk, found, term, body⟩
    have up : ∀ d e, d ≤ e → ∀ t : Rt,
        (∃ out, finish t f.ret blk.term = some out ∧
          match out with
          | .done v => Q t v
          | .jump dest => Wp prog (family d) f fuel (t.arrive blk.label) dest Q) →
        ∃ out, finish t f.ret blk.term = some out ∧
          match out with
          | .done v => Q t v
          | .jump dest => Wp prog (family e) f fuel (t.arrive blk.label) dest Q := by
      intro d e h t ⟨out, fin, k⟩
      refine ⟨out, fin, ?_⟩
      cases out with
      | done v => exact k
      | jump dest => exact Wp.mono (mono e) (le d e h) (fun _ _ h => h) k
    obtain ⟨d, body⟩ := Body.bounded mono le reach up (fun t ⟨out, fin, k⟩ => by
      cases out with
      | done v => exact ⟨0, _, fin, k⟩
      | jump dest =>
        obtain ⟨d, k⟩ := ih k
        exact ⟨d, _, fin, k⟩) body
    exact ⟨d, blk, found, term, body⟩

/-- Each body meets its contract while relying only on calls of smaller
measure. This is the sole per-function obligation. -/
def Discharges (prog : String → Option Fn) (init : String → List Word → Rt)
    (C : Contracts) (μ : String → List Word → Nat) : Prop :=
  ∀ n c a, C n = some c → c.pre a → ∃ g fuel, prog n = some g ∧
    Wp prog (assumeWhen C fun m b => μ m b < μ n a) g fuel (entryState g a (init n a)) "entry"
      (fun _ v => c.post a v)

/-- Every contracted function returns a value allowed by its contract, with
a call depth bounded by the measure of its arguments. -/
theorem Discharges.result {C : Contracts} {μ} (ok : Discharges prog init C μ)
    {n c a} (found : C n = some c) (pre : c.pre a) :
    ∃ d v, c.post a v ∧ linked prog init d n a (· = v) := by
  induction h : μ n a using Nat.strongRecOn generalizing n a c with
  | ind k ih =>
    obtain ⟨g, fuel, body, checked⟩ := ok n c a found pre
    have reach : ∀ m b K, assumeWhen C (fun m b => μ m b < μ n a) m b K →
        ∃ d v, K v ∧ linked prog init d m b (· = v) := by
      intro m b K ⟨c', found', less, pre', post⟩
      obtain ⟨d, v, allowed, run⟩ := ih (μ m b) (h ▸ less) found' pre' rfl
      exact ⟨d, v, post v allowed, run⟩
    obtain ⟨d, run⟩ := Wp.bounded linked_mono (fun _ _ h _ _ _ => linked_le h) reach checked
    -- Fix the value actually returned by the linked body.
    obtain ⟨v, ⟨_, allowed⟩, run⟩ := Wp.result (linked_exact d) (linked_mono d) run
    exact ⟨d + 1, v, allowed, g, fuel, body, run⟩

/-- Replace every assumed contract in a verified caller by execution of the
callee bodies. -/
theorem composition {C : Contracts} {μ} (ok : Discharges prog init C μ)
    {f : Fn} {fuel r label Q} (caller : Wp prog (assume C) f fuel r label Q) :
    ∃ d, Wp prog (linked prog init d) f fuel r label Q := by
  refine Wp.bounded linked_mono (fun _ _ h _ _ _ => linked_le h) ?_ caller
  intro n a K ⟨c, found, _, pre, post⟩
  obtain ⟨d, v, allowed, run⟩ := ok.result found pre
  exact ⟨d, v, post v allowed, run⟩

/-! ## Machine paths -/

/-- The response of the LLVM call instruction carrying a returned value. -/
def response : Option Ty → Scalar → EffectResponse
  | none, _ => .unit
  | some _, .poison => .poison
  | some _, .word x => .word x.toUInt64

/-- Answer a pending call with the one result of the interpretation. The
handler leaves the surrounding machine state unchanged. -/
def answer (p : Platform) (prog : String → Option Fn) (calls : Calls) : Handler p :=
  fun s c req res l u =>
    u = s ∧ l = .tau ∧ ∃ frame st rest n call g args v,
      (s.cpus c).control = .running frame ∧ frame.block.body = st :: rest ∧
      site st.body = some (n, call) ∧ req = .call n ∧ prog n = some g ∧
      argWords frame.rt g call.args = some args ∧ calls n args (· = v) ∧
      res = response call.ret v

theorem site_some {i : Instr} {n : String} {c : Call} (h : site i = some (n, c)) :
    i = .call c ∧ c.callee = .fn n ∧ localCall c = false ∧ memCall c = none := by
  cases i with
  | call c' =>
    cases target : c'.callee <;> cases plain : localCall c' <;> cases bytes : memCall c' <;>
      simp [site, target, plain, bytes] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, target, plain, bytes⟩
  | _ => simp [site] at h

variable {p : Platform} {resolve : Resolve}

private theorem body_steps (exact_calls : Exact calls) (c : CpuId)
    (f : Fn) (blk : Block) {body : List Stmt} :
    ∀ {r : Rt} {Q : Rt → Prop} (s : Effect.State p),
      (s.cpus c).control = .running ⟨f, { blk with body := body }, r⟩ →
      Body prog calls r body Q →
      ∃ t trace, Q t ∧ Steps (Effect.machine p resolve (answer p prog calls) c) s trace
        (setControl s c (.running ⟨f, { blk with body := [] }, t⟩)) := by
  induction body with
  | nil =>
    intro r Q s pc ok
    refine ⟨r, [], ok, ?_⟩
    have same : setControl s c (.running ⟨f, { blk with body := [] }, r⟩) = s := by
      rw [← pc]
      simp only [setControl]
      cases s
      simp only [MachineState.mk.injEq, and_true]
      funext i
      split
      · subst i; rfl
      · rfl
    rw [same]
    exact .refl s
  | cons st rest ih =>
    intro r Q s pc ok
    have advance : ∀ (u : Rt) (trace : Trace) (label : Label),
        (Effect.machine p resolve (answer p prog calls) c).step s label
          (setControl s c (.running ⟨f, { blk with body := rest }, u⟩)) →
        Body prog calls u rest Q →
        ∃ t trace, Q t ∧ Steps (Effect.machine p resolve (answer p prog calls) c) s trace
          (setControl s c (.running ⟨f, { blk with body := [] }, t⟩)) := by
      intro u _ label first tail
      obtain ⟨t, trace, q, path⟩ := ih (setControl s c (.running ⟨f, { blk with body := rest }, u⟩))
        (by simp [setControl]) tail
      refine ⟨t, label :: trace, q, .step first ?_⟩
      have twice : ∀ x y, setControl (setControl s c x) c y = setControl s c y := by
        intro x y
        simp only [setControl]
        congr 1
        funext i
        split <;> rfl
      rwa [twice] at path
    simp only [Body] at ok
    split at ok
    next n call direct =>
      obtain ⟨g, args, found, passed, _, ret⟩ := ok
      obtain ⟨v, ⟨u, got, tail⟩, result⟩ := exact_calls _ _ _ ret
      obtain ⟨instr, target, plain, bytes⟩ := site_some direct
      have priv : internal r st.body = false := by
        simp [instr, internal, privateMem, plain, bytes]
      have pending : ∃ k, next resolve ⟨f, { blk with body := st :: rest }, r⟩ = .vis (.call n) k ∧
          k (response call.ret v) = .running ⟨f, { blk with body := rest }, u⟩ := by
        simp only [next, priv, Bool.false_eq_true, ↓reduceIte]
        simp only [instr, target, bytes, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        refine ⟨_, rfl, ?_⟩
        cases ty : call.ret with
        | none =>
          simp only [ty, receive, Option.some.injEq] at got
          subst u
          rfl
        | some t =>
          cases v with
          | poison =>
            simp only [ty, receive, Option.some.injEq] at got
            subst u
            rfl
          | word x =>
            simp only [ty, receive] at got
            split at got
            next fits =>
              cases got
              have small : x < 2 ^ 64 :=
                Nat.lt_of_lt_of_le fits.1 (Nat.pow_le_pow_right (by decide) fits.2)
              have kept : x.toUInt64.toNat = x := by
                simp [Nat.toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]
              simp only [response, resume, kept, maskU, Nat.mod_eq_of_lt fits.1]
            next => contradiction
      obtain ⟨k, pending, resumed⟩ := pending
      refine advance u [] .tau ?_ tail
      have step := Effect.Step.vis (p := p) (resolve := resolve) (handle := answer p prog calls)
        (c := c) s s _ _ k (response call.ret v) .tau pc pending
        ⟨rfl, rfl, ⟨f, { blk with body := st :: rest }, r⟩, st, rest, n, call, g, args, v,
          pc, rfl, direct, rfl, found, passed,
          result, rfl⟩
      rwa [resumed] at step
    next direct =>
      obtain ⟨priv, u, step, tail⟩ := ok
      refine advance u [] .tau (.tau s ⟨f, { blk with body := st :: rest }, r⟩ _ pc ?_) tail
      simp [next, priv, step, resume]

/-- A verified function runs to a return on the machine, answering each call
from the interpretation, and satisfies its postcondition there. -/
theorem Wp.machine (exact_calls : Exact calls) (c : CpuId) {f : Fn}
    {Q : Rt → Scalar → Prop} :
    ∀ {fuel : Nat} {r : Rt} {label : String}, Wp prog calls f fuel r label Q →
      ∃ blk, f.blocks.find? (fun b => b.label == label) = some blk ∧
        ∀ s : Effect.State p, (s.cpus c).control = .running ⟨f, blk, r⟩ →
          ∃ t v trace, Q t v ∧
            Steps (Effect.machine p resolve (answer p prog calls) c) s trace
              (setControl s c (.halted v)) := by
  intro fuel
  induction fuel with
  | zero => intro r label ok; exact ok.elim
  | succ fuel ih =>
    intro r label ⟨blk, found, term, body⟩
    refine ⟨blk, found, fun s pc => ?_⟩
    obtain ⟨t, trace, ⟨out, fin, k⟩, path⟩ :=
      body_steps (resolve := resolve) exact_calls c f blk (body := blk.body) s pc body
    let last : Frame := ⟨f, { blk with body := [] }, t⟩
    let mid : Effect.State p := setControl s c (.running last)
    have atEnd : (mid.cpus c).control = .running last := by simp [mid, setControl]
    have twice : ∀ x, setControl mid c x = setControl s c x := by
      intro x
      simp only [mid, setControl]
      congr 1
      funext i
      split <;> rfl
    cases out with
    | done v =>
      refine ⟨t, v, _, k, path.trans (.single (M := Effect.machine p resolve _ c) (l := .tau) ?_)⟩
      have ret : next resolve last = .ret v := by simp [next, last, term, fin]
      have step := Effect.Step.ret (p := p) (resolve := resolve) (handle := answer p prog calls)
        (c := c) mid last v atEnd ret
      rwa [twice] at step
    | jump dest =>
      obtain ⟨nextBlk, there, run⟩ := ih k
      let entry : Control := .running ⟨f, nextBlk, t.arrive blk.label⟩
      let u : Effect.State p := setControl s c entry
      obtain ⟨t', v, rest, q, tail⟩ := run u (by simp [u, entry, setControl])
      have collapse : setControl u c (.halted v) = setControl s c (.halted v) := by
        simp only [u, setControl]
        congr 1
        funext i
        split <;> rfl
      refine ⟨t', v, _, q, path.trans (.step (l := .tau) (s₂ := u) ?_ (collapse ▸ tail))⟩
      have jump : next resolve last = .tau entry := by
        simp [next, last, term, fin, there, entry]
      have step := Effect.Step.tau (p := p) (resolve := resolve) (handle := answer p prog calls)
        (c := c) mid last entry atEnd jump
      rwa [twice] at step

/-- Per-function contracts and one caller proof give a machine path in which
every answered call is the result of executing its body. -/
theorem composition_machine {C : Contracts} {μ} (ok : Discharges prog init C μ) (c : CpuId)
    {f : Fn} {fuel r label Q} (caller : Wp prog (assume C) f fuel r label Q) :
    ∃ d blk, f.blocks.find? (fun b => b.label == label) = some blk ∧
      ∀ s : Effect.State p, (s.cpus c).control = .running ⟨f, blk, r⟩ →
        ∃ t v trace, Q t v ∧
          Steps (Effect.machine p resolve (answer p prog (linked prog init d)) c) s trace
            (setControl s c (.halted v)) := by
  obtain ⟨d, run⟩ := composition ok caller
  obtain ⟨blk, found, path⟩ :=
    Wp.machine (p := p) (resolve := resolve) (linked_exact d) c run
  exact ⟨d, blk, found, path⟩

end Klean.Llvm.Symbolic.Call
