import Solver.Core.Projection
import Solver.Flow.SSA
import Solver.Llvm.Effect
import Solver.Llvm.Summary

/-! Definite scalar registers at branch and switch dispatch. A certificate
supplies sparse block entry sets. Every edge must establish the destination
set, including back edges. Untracked results, including those of external
calls, kill any older binding unless a certificate opts into
`results`, which `VerifiedDefinedCalls` backs with an explicit contract.
A certificate may also name the phis of a block that bind words. Every edge
into the block must then give each of them a definite input. -/
namespace Solver.EndToEnd.Dispatch
open Solver.Core Solver.Machine Klean.Llvm Klean.Llvm.Effect

abbrev Names := List String
abbrev Facts := List (String × Names)

def incoming (facts : Facts) (label : String) : Names :=
  ((facts.find? fun x => x.1 == label).map Prod.snd).getD []

def known (xs : Names) : Val → Bool
  | .reg n => xs.contains n
  | .int .. | .null | .glob _ => true
  | _ => false

/-- A shift by a literal below the width, without wrap or exact flags, yields
a word for every left operand. -/
def shiftInRange (op : BinOp) (fl : Flags) (m : Nat) (b : Val) : Bool :=
  (op == .shl || op == .lshr || op == .ashr) && !fl.nsw && !fl.nuw && !fl.exact &&
    match cval [] m b with
    | some y => decide (y < m)
    | none => false

private theorem shift_total {op : BinOp} {fl : Flags} {m x y : Nat} {b : Val} {r : Rt}
    (ok : shiftInRange op fl m b = true) (read : evalVal r m b = some y) :
    evalBinop op fl m x y ≠ none := by
  simp only [shiftInRange, Bool.and_eq_true, Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨⟨kind, nsw⟩, nuw⟩, exact⟩, amount⟩ := ok
  split at amount
  · rename_i c literal
    have same := evalVal_of_cval [] r m (by simp [AgreeAt]) b c literal
    rw [read] at same
    cases same
    have below : y < m := of_decide_eq_true amount
    have low : y % 2 ^ m = y :=
      Nat.mod_eq_of_lt (Nat.lt_trans below Nat.lt_two_pow_self)
    have inRange : ¬ m ≤ y := Nat.not_le.mpr below
    cases op <;> first
      | (exfalso; revert kind; decide)
      | simp [evalBinop, low, inRange, nsw, nuw, exact]
  · cases amount

/-- A call that only a callee can resume. Intrinsics and assembly are effects
of the caller, so no callee contract covers their results. -/
def answered (a : Call) : Bool := !localCall a && (memCall a).isNone && SSA.external a

def produces (xs : Names) (reads : Bool) (i : Instr) (results : Bool := false) : Bool :=
  match i with
  | .icmp _ _ a b => known xs a && known xs b
  | i@(.binop op fl w a b) =>
    (instrSafe [] i || shiftInRange op fl (if w == 0 then 32 else w) b) &&
      known xs a && known xs b
  | .select c _ a b => known xs c && known xs a && known xs b
  | .zext _ _ a nneg => !nneg && known xs a
  | .sext _ _ a => known xs a
  | .ptrtoint _ a => known xs a
  | .trunc _ _ a fl => !fl.nsw && !fl.nuw && known xs a
  | .freeze .. => true
  | .gep _ base steps => known xs base && steps.all fun s => known xs s.value
  | .alloca .. => true
  | .load .. => reads
  | .call a =>
    match scalarCall a with
    | some (op, _) => op.preservesWords && a.args.all (known xs)
    | none => results && answered a
  | _ => false

def isPhi (st : Stmt) : Bool :=
  match st.body with
  | .phi .. => true
  | _ => false

/-- No phi follows any other instruction. -/
def phisLead : List Stmt → Bool
  | [] => true
  | st :: rest => if isPhi st then phisLead rest else rest.all (!isPhi ·)

/-- On the edge from `pred`, every phi in `ready` selects a definite input. -/
def feeds (ready : Names) (pred : String) (xs : Names) (body : List Stmt) : Bool :=
  (body.takeWhile isPhi).all fun st =>
    match st.result, st.body with
    | some n, .phi _ inc =>
      !ready.contains n || (inc.find? fun x => x.2 == pred).any fun x => known xs x.1
    | _, _ => true

/-- Restrict a load contract to the register names actually needed by the
proof. A missing list denotes the original, all-results contract. -/
def demanded (slice : Option Names) (n : String) : Bool :=
  match slice with
  | none => true
  | some names => names.contains n

def advance (slice : Option Names) (reads : Bool) (xs : Names) (st : Stmt) (results : Bool := false)
    (ready : Names := []) : Names :=
  match st.result with
  | none => xs
  | some n =>
    if produces xs (reads && demanded slice n) st.body results || (isPhi st && ready.contains n) then n :: xs
    else xs.filter (· != n)

def supported : Instr → Bool
  | .extram .. => false
  | _ => true

def holds (r : Rt) (xs : Names) : Prop :=
  ∀ n ∈ xs, ∃ v, r.get n = some (.word v)

variable {r t : Rt} {xs : Names} {reads : Bool} {st : Stmt}

private theorem value {v : Val} (h : holds r xs) (k : known xs v = true) (w : Nat) :
    ∃ x, evalScalar r w v = some (.word x) := by
  cases v <;> simp [known, evalScalar] at k ⊢
  exact h _ k

theorem other {n m : String} (v : Scalar) (ne : m ≠ n) :
    (r.set n v).get m = r.get m := by
  simp only [Rt.set, Rt.get, List.find?_cons, beq_eq_false_iff_ne.mpr (Ne.symm ne),
    List.find?_filter]
  have eq : (fun a : String × Scalar => decide ((a.1 != n) = true ∧ (a.1 == m) = true)) =
      (fun a => a.1 == m) := by
    funext a
    by_cases e : a.1 = m <;> simp [e, ne]
  rw [eq]

/-- Insertion writes only the pair table, so every register keeps its value. -/
private theorem insertvalue_get {r t : Rt} {name : Option String} {src ins : Val}
    {idx : Nat} {m : String}
    (step : applyInstr r name (.insertvalue src ins idx) = some t)
    (ne : name ≠ some m) : t.get m = r.get m := by
  simp only [applyInstr, Option.bind_eq_bind, Option.bind_eq_some_iff] at step
  obtain ⟨x, hx, ht⟩ := step
  cases found : r.insertPair src x idx name with
  | some u =>
    rw [found] at ht
    obtain ⟨rfl⟩ := Option.some.inj ht
    simp only [Rt.get]
    rw [Rt.insertPair_regs found]
  | none =>
    rw [found] at ht
    obtain ⟨rfl⟩ := Option.some.inj ht
    show (r.havoc name).get m = r.get m
    unfold Rt.havoc
    cases hname : name with
    | none => rfl
    | some n => exact other _ (fun e => ne (hname.trans (congrArg some e.symm)))

theorem keep {name : Option String} {i : Instr} {m : String}
    (ok : supported i = true) (step : applyInstr r name i = some t)
    (ne : name ≠ some m) : t.get m = r.get m := by
  have bind (v : Scalar) : (r.bindResult name v).get m = r.get m := by
    cases name with
    | none => rfl
    | some n => exact other v (Ne.symm (fun e => ne (congrArg some e)))
  cases i <;> simp only [supported, Bool.false_eq_true] at ok
  all_goals first
    | exact insertvalue_get step ne
    | skip
  all_goals
    simp only [applyInstr, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at step
    repeat' first
      | (subst t; first | rfl | exact bind _)
      | obtain ⟨_, _, step⟩ := step
      | split at step
      | simp only [Option.some.injEq, Option.bind_eq_some_iff] at step
    all_goals first | rfl | exact bind _

private theorem words {α : Type} {f : α → Option Scalar} {l : List α} {out : List Scalar}
    (all : ∀ a ∈ l, ∃ v, f a = some (.word v)) (h : l.mapM f = some out) :
    ∃ ws : List Word, out = ws.map Scalar.word := by
  induction l generalizing out with
  | nil => exact ⟨[], by simpa using h.symm⟩
  | cons a l ih =>
    obtain ⟨v, hv⟩ := all a List.mem_cons_self
    simp only [List.mapM_cons, hv, Option.bind_eq_bind, Option.bind_some,
      Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨rest, hr, rfl⟩ := h
    obtain ⟨ws, rfl⟩ := ih (fun b mem => all b (List.mem_cons_of_mem _ mem)) hr
    exact ⟨v :: ws, rfl⟩

/-- A tracked scalar call binds a word on success. Its value comes from the
internal evaluator, so this needs no assumption about external returns. -/
theorem scalarResult {a : Call} {n : String}
    (h : holds r xs) (ok : produces xs reads (.call a) = true)
    (step : applyInstr r (some n) (.call a) = some t) : ∃ v, t.get n = some (.word v) := by
  cases sc : scalarCall a with
  | none => simp [produces, sc] at ok
  | some pair =>
    obtain ⟨op, w⟩ := pair
    simp only [produces, sc, Bool.and_eq_true] at ok
    simp only [applyInstr, sc, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at step
    obtain ⟨args, inputs, v, run, rfl⟩ := step
    obtain ⟨ws, rfl⟩ := words (fun a mem => value h (List.all_eq_true.mp ok.2 a mem) w) inputs
    obtain ⟨x, rfl⟩ := ScalarOp.word_of_eval ok.1 run
    exact ⟨x, by simp [Rt.bindResult, Rt.set, Rt.get]⟩

/-- A join of literal words needs no facts about the incoming register
snapshot, even if an earlier phi has overwritten one of its names. -/
theorem literalPhi {inc : List (Val × String)} {name : Option String} {ty : Ty}
    (ok : inc.all (fun e => known [] e.1) = true)
    (step : applyInstr r name (.phi ty inc) = some t) :
    ∃ v, t.regs = (r.bindResult name (.word v)).regs := by
  simp only [applyInstr, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at step
  obtain ⟨e, found, x, read, rfl⟩ := step
  obtain ⟨v, word⟩ := value (r := r.phiSource) (xs := []) (by simp [holds])
    (List.all_eq_true.mp ok e (List.mem_of_find?_eq_some found)) ty.bits
  rw [word] at read
  cases read
  exact ⟨v, rfl⟩

private theorem result {i : Instr} {n : String}
    (h : holds r xs) (inside : internal r i = true)
    (ok : produces xs reads i results = true)
    (load : ∀ ty p a, i = .load ty p a → ∃ v, t.get n = some (.word v))
    (step : applyInstr r (some n) i = some t) : ∃ v, t.get n = some (.word v) := by
  have bind (v : Word) : ∃ x, (r.bindResult (some n) (.word v)).get n = some (.word x) :=
    ⟨v, by simp [Rt.bindResult, Rt.set, Rt.get]⟩
  cases i <;> simp only [produces, Bool.and_eq_true, Bool.not_eq_true',
    Bool.false_eq_true] at ok
  case load => exact load _ _ _ rfl
  case call a =>
    cases sc : scalarCall a with
    | none =>
      cases bytes : memCall a with
      | none =>
        have marker : (lifetimeMarker a).isSome = true := by
          simpa [internal, privateMem, localCall, sc, bytes] using inside
        simp [sc, answered, localCall, marker] at ok
      | some _ => simp [sc, answered, bytes] at ok
    | some _ => exact scalarResult (reads := reads) h (by simpa [produces, sc] using ok) step
  case binop op fl w a b =>
    let m := if w == 0 then 32 else w
    obtain ⟨x, hx⟩ := value h ok.1.2 m
    obtain ⟨y, hy⟩ := value h ok.2 m
    have vx : evalVal r m a = some x := by simp [evalVal, hx, Scalar.concrete]
    have vy : evalVal r m b = some y := by simp [evalVal, hy, Scalar.concrete]
    have safe : evalBinop op fl m x y ≠ none := by
      rcases (Bool.or_eq_true _ _).mp ok.1.1 with pure | shift
      · exact evalBinop_of_instrSafe [] r op fl w a b x y pure (by simp [AgreeAt]) vx vy
      · exact shift_total shift vy
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp safe
    have total : evalBinary op fl m (.word x) (.word y) = some (.word v) := by
      cases op <;> simp [evalBinary, deferred, hv]
    dsimp only [m] at hx hy total
    simp only [applyInstr, hx, hy, total, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def, Option.some.injEq] at step
    subst t
    exact bind _
  case icmp pred w a b =>
    obtain ⟨x, hx⟩ := value h ok.1 (if w == 0 then 32 else w)
    obtain ⟨y, hy⟩ := value h ok.2 (if w == 0 then 32 else w)
    simp only [applyInstr, hx, hy, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at step
    subst t
    exact bind _
  case select c ty a b =>
    obtain ⟨x, hx⟩ := value h ok.1.1 1
    obtain ⟨y, hy⟩ := value h ok.1.2 ty.bits
    obtain ⟨z, hz⟩ := value h ok.2 ty.bits
    simp only [applyInstr, hx, Option.bind_eq_bind, Option.bind_some, hy, hz,
      Option.pure_def, Option.some.injEq] at step
    subst t
    exact bind _
  case gep elem base steps =>
    obtain ⟨x, hx⟩ := value h ok.1 64
    simp only [applyInstr, hx, Option.bind_eq_bind, Option.bind_some,
      Option.bind_eq_some_iff] at step
    obtain ⟨indices, read, step⟩ := step
    obtain ⟨ws, rfl⟩ :=
      words (fun s mem => value h (List.all_eq_true.mp ok.2 s mem) s.ty.bits) read
    split at step
    · rename_i poisoned
      rcases (Bool.or_eq_true _ _).mp poisoned with poisonedBase | index
      · cases poisonedBase
      · obtain ⟨a, mem, eq⟩ := List.contains_iff_exists_mem_beq.mp index
        cases a
        · cases eq
        · simp at mem
    · simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at step
      obtain ⟨_, _, _, _, rfl⟩ := step
      exact bind _
  case alloca elem count bits =>
    cases count with
    | none =>
      simp only [applyInstr, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at step
      obtain ⟨_, _, rfl⟩ := step
      exact bind _
    | some c =>
      simp only [applyInstr, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at step
      obtain ⟨_, _, _, _, rfl⟩ := step
      exact bind _
  case trunc fw tw a fl =>
    obtain ⟨x, hx⟩ := value h ok.2 fw
    simp [applyInstr, hx, evalTrunc, ok.1.1, ok.1.2] at step
    subst t
    exact bind _
  case freeze ty v =>
    by_cases eq : (v == Val.undef) = true
    · simp [applyInstr, eq] at step
      subst t
      exact bind _
    · simp [applyInstr, eq, Option.bind_eq_some_iff] at step
      obtain ⟨x, _, rfl⟩ := step
      cases x <;> exact bind _
  case zext fw tw a nneg =>
    obtain ⟨x, hx⟩ := value h ok.2 fw
    simp [applyInstr, hx, evalZext, ok.1, Scalar.map] at step
    subst t
    exact bind _
  case ptrtoint tw a =>
    obtain ⟨x, hx⟩ := value h ok 64
    simp only [applyInstr, hx, evalPtrtoint, Option.bind_eq_bind, Option.bind_some,
      Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at step
    obtain ⟨y, flat, rfl⟩ := step
    split at flat <;> cases flat
    exact bind _
  case sext fw tw a =>
    obtain ⟨x, hx⟩ := value h ok fw
    simp [applyInstr, hx, Scalar.map] at step
    subst t
    exact bind _

def targets : Term → Names
  | .br t => [t]
  | .cbr _ t e => [t, e]
  | .switch _ d cs => d :: cs.map Case.target
  | _ => []

def selector (xs : Names) : Term → Bool
  | .cbr v .. | .switch v .. => known xs v
  | .br .. | .ret .. | .unreachable => true
  | _ => false

/-- `joins` lists, by block, the phi results that the block may rely on. -/
def blockOK (slice : Option Names) (facts : Facts) (reads : Bool) (xs : Names) (b : Block)
    (results : Bool := false) (joins : Facts := []) (blocks : List Block := []) : Bool :=
  let out := b.body.foldl
    (fun ys st => advance slice reads ys st results (incoming joins b.label)) xs
  b.body.all (fun s => supported s.body) && phisLead b.body && selector out b.term &&
    (targets b.term).all fun l => (incoming facts l).all out.contains &&
      (blocks.find? fun a => a.label == l).all fun d =>
        feeds (incoming joins l) b.label out d.body

def check (fn : Fn) (facts : Facts) (reads : Bool) (results : Bool := false)
    (joins : Facts := []) (slice : Option Names := none) : Bool :=
  (fn.blocks.any fun b => b.label == "entry") &&
  (incoming facts "entry").all (fn.params.map Prod.fst).contains &&
  (incoming joins "entry").isEmpty &&
  fn.blocks.all fun b =>
    blockOK slice facts reads (incoming facts b.label) b results joins fn.blocks

/-- The load premise only constrains an actual change of control that
resumes execution after a load. Faults and stuttering need no result. -/
def loadStep (slice : Option Names) (reads : Bool) (x y : Control) : Prop :=
  reads = true → y ≠ x → ∀ f g n ty ptr a rest,
    demanded slice n = true → x = .running f → y = .running g →
    f.block.body = ⟨some n, .load ty ptr a⟩ :: rest →
    ∃ v, g.rt.get n = some (.word v)

/-- The call premise constrains only a change of control that resumes
execution after a callee's named result. -/
def callStep (results : Bool) (x y : Control) : Prop :=
  results = true → y ≠ x → ∀ f g n a rest,
    x = .running f → y = .running g →
    f.block.body = ⟨some n, .call a⟩ :: rest → answered a = true →
    ∃ v, g.rt.get n = some (.word v)

variable {slice : Option Names} {fn : Fn} {facts joins : Facts} {results : Bool}

/-- The promised phis that have not run yet select words on the edge taken. -/
def pending (ready : Names) (r : Rt) (body : List Stmt) : Prop :=
  ∀ st ∈ body.takeWhile isPhi, ∀ n ty inc, st = ⟨some n, .phi ty inc⟩ → n ∈ ready →
    ∃ p x, (inc.find? fun e => e.2 == r.pred) = some p ∧
      evalScalar r.phiSource ty.bits p.1 = some (.word x)

def inv (fn : Fn) (facts : Facts) (reads results : Bool) (joins : Facts := []) (slice : Option Names := none) :
    Control → Prop
  | .running f => f.fn = fn ∧ ∃ xs, holds f.rt xs ∧
      blockOK slice facts reads xs f.block results joins fn.blocks ∧
      pending (incoming joins f.block.label) f.rt f.block.body
  | _ => True

private theorem continueBlock {f : Frame} {rest : List Stmt}
    (same : f.fn = fn) (h : holds f.rt xs)
    (ok : blockOK slice facts reads xs f.block results joins fn.blocks = true)
    (wait : pending (incoming joins f.block.label) f.rt f.block.body)
    (body : f.block.body = st :: rest)
    (keepReg : ∀ m, st.result ≠ some m → t.get m = f.rt.get m)
    (keepEdge : isPhi st = true → t.phiSource = f.rt.phiSource ∧ t.pred = f.rt.pred)
    (word : ∀ n, st.result = some n →
      (produces xs (reads && demanded slice n) st.body results ||
        (isPhi st && (incoming joins f.block.label).contains n)) = true →
      (∀ ty ptr a, st.body = .load ty ptr a → ∃ v, t.get n = some (.word v)) →
      ∃ v, t.get n = some (.word v))
    (load : loadStep slice reads (.running f) (resume f rest t)) :
    inv fn facts reads results joins slice (resume f rest t) := by
  by_cases eq : resume f rest t = .running f
  · rw [eq]; exact ⟨same, xs, h, ok, wait⟩
  have lead : phisLead (st :: rest) = true := by
    rw [← body]
    simp only [blockOK, Bool.and_eq_true] at ok
    exact ok.1.1.2
  refine ⟨same, advance slice reads xs st results (incoming joins f.block.label), ?_, ?_, ?_⟩
  · intro m hm
    by_cases written : st.result = some m
    · simp only [advance, written] at hm
      split at hm
      · rename_i good
        apply word m written good
        intro ty ptr a he
        have read : (reads && demanded slice m) = true := by
          simp only [isPhi, he, Bool.false_and, Bool.or_false] at good
          simpa only [produces] using good
        obtain ⟨enabled, needed⟩ := Bool.and_eq_true_iff.mp read
        apply load enabled eq f { f with rt := t, block := { f.block with body := rest } }
          m ty ptr a rest needed rfl rfl
        rw [body, ← he, ← written]
      · simp at hm
    · rw [keepReg _ written]
      apply h
      unfold advance at hm
      split at hm
      · exact hm
      · split at hm <;> simp_all only [List.mem_cons, List.mem_filter,
          ne_eq, Option.some.injEq, bne_iff_ne] <;> grind
  · simp only [blockOK, body, List.all_cons, List.foldl_cons, Bool.and_eq_true] at ok
    have tail : phisLead rest = true := by
      unfold phisLead at lead
      split at lead
      · exact lead
      · cases rest with
        | nil => rfl
        | cons a l =>
          simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at lead
          simp only [phisLead, lead.1, Bool.false_eq_true, ↓reduceIte, lead.2]
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨ok.1.1.1.2, tail⟩, ok.1.2⟩, ok.2⟩
  · intro s mem n ty inc shape promised
    cases first : isPhi st with
    | true =>
      obtain ⟨source, pred⟩ := keepEdge first
      obtain ⟨p, x, found, value⟩ := wait s
        (by rw [body, List.takeWhile_cons, first]; exact List.mem_cons_of_mem _ mem)
        n ty inc shape promised
      exact ⟨p, x, by simpa only [pred] using found, by simpa only [source] using value⟩
    | false =>
      simp only [phisLead, first, Bool.false_eq_true, ↓reduceIte] at lead
      cases rest with
      | nil => simp at mem
      | cons a l =>
        simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at lead
        simp [lead.1] at mem

/-- An external call writes at most its own result register. Nothing is assumed about
the returned value or about memory, so the result stays untracked. -/
private theorem returned {f : Frame} {name : Option String} {a : Call} {rest : List Stmt}
    (same : f.fn = fn) (h : holds f.rt xs)
    (ok : blockOK slice facts reads xs f.block results joins fn.blocks = true)
    (wait : pending (incoming joins f.block.label) f.rt f.block.body)
    (body : f.block.body = ⟨name, .call a⟩ :: rest)
    (external : localCall a = false)
    (keeps : ∀ m, name ≠ some m → t.get m = f.rt.get m)
    (answer : results = true → answered a = true → ∀ n, name = some n →
      ∃ v, t.get n = some (.word v)) :
    inv fn facts reads results joins slice (resume f rest t) := by
  apply continueBlock same h ok wait body keeps (fun phi => nomatch phi)
  · intro n eq good _
    simp only [isPhi, Bool.false_and, Bool.or_false] at good
    cases sc : scalarCall a with
    | none =>
      simp only [produces, sc, Bool.and_eq_true] at good
      exact answer good.1 good.2 n eq
    | some _ => simp [localCall, sc] at external
  · intro _ _ f' g n ty ptr a' rest' _ hx _ hb
    cases hx
    rw [body] at hb
    cases hb

private theorem jumps {term : Term} {dest : String} {ty : Ty}
    (step : finish r ty term = some (.jump dest)) : dest ∈ targets term ∨
      localTerm term = false := by
  cases term <;> simp [finish, targets, localTerm, Option.bind_eq_some_iff] at step ⊢
  case ret v => cases v <;> simp [Option.bind_eq_some_iff] at step
  case br => exact step.symm
  case cbr =>
    obtain ⟨_, _, rfl⟩ := step
    split <;> simp
  case switch v d cs =>
    obtain ⟨x, _, rfl⟩ := step
    cases e : cs.find? (fun c => mask 64 c.value == x) with
    | none => simp
    | some c => exact .inr ⟨c, List.mem_of_find?_eq_some e, rfl⟩

private theorem jumpBlock {f : Frame} {dest : String} {b : Block}
    (checked : check fn facts reads results joins slice = true) (same : f.fn = fn)
    (h : holds f.rt xs) (ok : blockOK slice facts reads xs f.block results joins fn.blocks = true)
    (empty : f.block.body = []) (localOk : localTerm f.block.term = true)
    (step : finish f.rt f.fn.ret f.block.term = some (.jump dest))
    (found : f.fn.blocks.find? (fun a => a.label == dest) = some b) :
    inv fn facts reads results joins slice (.running ⟨f.fn, b, f.rt.arrive f.block.label⟩) := by
  rw [same] at found
  have edge := (jumps step).resolve_right (by simp [localOk])
  have sub := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 dest edge)
  simp only [empty, List.foldl_nil, found, Option.all_some] at sub
  have label : b.label = dest := by simpa using (List.find?_some (p := fun a : Block => a.label == dest) found)
  refine ⟨same, incoming facts b.label, ?_, List.all_eq_true.mp
    (Bool.and_eq_true_iff.mp checked).2 b (List.mem_of_find?_eq_some found), ?_⟩
  · intro n hn
    rw [label] at hn
    exact h n (by simpa using List.all_eq_true.mp sub.1 n hn)
  · intro s mem n ty inc shape promised
    change n ∈ incoming joins b.label at promised
    rw [label] at promised
    have fed := List.all_eq_true.mp sub.2 s mem
    simp only [shape, List.contains_iff_mem.mpr promised, Bool.not_true, Bool.false_or,
      Option.any_eq_true] at fed
    obtain ⟨p, chosen, definite⟩ := fed
    have regs : holds (f.rt.arrive f.block.label).phiSource xs := h
    obtain ⟨x, hx⟩ := value regs definite ty.bits
    exact ⟨p, x, chosen, hx⟩

private def follows (slice : Option Names) (P : Control → Prop) (reads results : Bool) (f : Frame) : Outcome → Prop
  | .ret _ => True
  | .tau y => loadStep slice reads (.running f) y → callStep results (.running f) y → P y
  | .vis req k => (∀ n, req ≠ .call n) → ∀ a, loadStep slice reads (.running f) (k a) → P (k a)

private theorem next_ok {f : Frame} (resolve : Resolve)
    (checked : check fn facts reads results joins slice = true)
    (start : inv fn facts reads results joins slice (.running f)) :
    follows slice (inv fn facts reads results joins slice) reads results f (next resolve f) := by
  obtain ⟨same, xs, h, ok, wait⟩ := start
  have failed (why) : follows slice (inv fn facts reads results joins slice) reads results f (fault why) :=
    fun _ _ _ => trivial
  unfold next
  cases body : f.block.body with
  | nil =>
    by_cases loc : localTerm f.block.term = true
    · simp only [loc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases move : finish f.rt f.fn.ret f.block.term with
      | none => exact failed _
      | some e =>
        cases e with
        | done => trivial
        | jump dest =>
          dsimp only
          cases found : f.fn.blocks.find? (fun a => a.label == dest) with
          | none => exact failed _
          | some b => exact fun _ _ => jumpBlock checked same h ok body loc move found
    · simp only [show localTerm f.block.term = false by simp [loc], Bool.not_false, ↓reduceIte]
      exact failed _
  | cons st rest =>
    have valid : supported st.body = true := by
      have all := (Bool.and_eq_true_iff.mp
        (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1).1
      rw [body, List.all_cons] at all
      exact (Bool.and_eq_true_iff.mp all).1
    by_cases inside : internal f.rt st.body = true
    · simp only [inside, ↓reduceIte]
      cases step : applyInstr f.rt st.result st.body with
      | none => exact failed _
      | some t =>
        refine fun load _ =>
          continueBlock same h ok wait body (fun _ ne => keep valid step ne) ?_ ?_ load
        · intro phi
          obtain ⟨name, i⟩ := st
          cases i <;> simp only [isPhi, Bool.false_eq_true] at phi
          refine ⟨phi_preserves_source step, ?_⟩
          simp only [applyInstr, Option.bind_eq_bind, Option.bind_eq_some_iff,
            Option.pure_def, Option.some.injEq] at step
          obtain ⟨_, _, _, _, rfl⟩ := step
          cases name <;> rfl
        · intro n eq good load
          rw [eq] at step
          rcases (Bool.or_eq_true _ _).mp good with good | joined
          · exact result h inside good load step
          obtain ⟨name, i⟩ := st
          cases i <;> simp only [isPhi, Bool.false_and, Bool.false_eq_true] at joined
          case phi ty inc =>
          simp only [Bool.true_and, List.contains_iff_mem] at joined
          obtain ⟨p, x, found, read⟩ := wait ⟨name, .phi ty inc⟩
            (by rw [body]; exact List.mem_cons_self) n ty inc (by simp only at eq; rw [eq]) joined
          simp only [applyInstr, found, read, Option.bind_eq_bind, Option.bind_some,
            Option.pure_def, Option.some.injEq] at step
          subst t
          exact ⟨x, by simp [Rt.bindResult, Rt.set, Rt.get]⟩
    · simp only [inside, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨name, i⟩ := st
      cases i <;> simp only [internal, supported, not_true_eq_false] at inside valid
      case load ty ptr a =>
        dsimp only
        cases ac : access resolve f.rt ty ptr with
        | none => exact failed _
        | some pair =>
          intro _ res
          cases res with
          | faulted | unit => exact fun _ => trivial
          | poison | word =>
            apply continueBlock same h ok wait body
            · intro m ne
              cases name with
              | none => rfl
              | some n => exact other _ (fun e => ne (congrArg some e.symm))
            · exact fun phi => nomatch phi
            · intro n _ _ load
              exact load ty ptr a rfl
      case store ty ptr v a =>
        have resumed : loadStep slice reads (.running f) (resume f rest f.rt) →
            inv fn facts reads results joins slice (resume f rest f.rt) := by
          apply continueBlock same h ok wait body (fun _ _ => rfl) (fun phi => nomatch phi)
          intro n _ good
          simp [produces, isPhi] at good
        dsimp only
        cases ac : access resolve f.rt ty ptr <;> cases val : evalScalar f.rt ty.bits v <;>
          try exact failed _
        rename_i pair x
        cases x <;> intro _ res <;> cases res <;> first | exact resumed | exact fun _ => trivial
      case call a =>
        dsimp only
        cases a.callee <;> try exact failed _
        dsimp only
        split <;> exact fun ordinary => absurd rfl (ordinary _)

private theorem boundParam (ps : List (String × Ty)) (args : List Word)
    (len : ps.length = args.length) {n : String} (mem : n ∈ ps.map Prod.fst) :
    ∃ v, (((ps.zip args).map fun p => (p.1.1, Scalar.word p.2)).find?
      (fun p => p.1 == n)).map Prod.snd = some (.word v) := by
  induction ps generalizing args with
  | nil => simp at mem
  | cons p ps ih =>
    cases args with
    | nil => simp at len
    | cons x args =>
      by_cases e : p.1 = n
      · exact ⟨x, by simp [e]⟩
      · simp [e, Ne.symm e] at mem ⊢
        simpa using ih args (by simpa using len) (by simpa using mem)

def entry (fn : Fn) (x : Control) : Prop :=
  ∃ args r, fn.params.length = args.length ∧ enter fn args r = some x

private theorem initial {x : Control} (start : entry fn x)
    (checked : check fn facts reads results joins slice = true) :
    inv fn facts reads results joins slice x := by
  obtain ⟨args, rt, len, pc⟩ := start
  simp only [enter, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at pc
  obtain ⟨b, found, rfl⟩ := pc
  have label : b.label = "entry" := by
    simpa using (List.find?_some (p := fun a : Block => a.label == "entry") found)
  have parts := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1
  refine ⟨rfl, incoming facts b.label, ?_, List.all_eq_true.mp
    (Bool.and_eq_true_iff.mp checked).2 b (List.mem_of_find?_eq_some found), ?_⟩
  · intro n hn
    rw [label] at hn
    exact boundParam fn.params args len (by
      simpa using List.all_eq_true.mp (Bool.and_eq_true_iff.mp parts.1).2 n hn)
  · intro _ _ n _ _ _ promised
    change n ∈ incoming joins b.label at promised
    rw [label, List.isEmpty_iff.mp parts.2] at promised
    cases promised

/-- Every reached conditional terminator can evaluate its selector.
This property does not require execution to reach a terminator. -/
def safe : Control → Prop
  | .running f => f.block.body = [] →
    match f.block.term with
    | .cbr v .. => ∃ x, evalVal f.rt 1 v = some x
    | .switch v .. => ∃ x, evalVal f.rt 64 v = some x
    | _ => True
  | _ => True

private theorem dispatch {x : Control} (h : inv fn facts reads results joins slice x) : safe x := by
  cases x with
  | running f =>
    obtain ⟨_, xs, regs, ok, _⟩ := h
    intro empty
    have k := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
    rw [empty, List.foldl_nil] at k
    have word (v : Val) (w : Nat) (ok : known xs v = true) : ∃ x, evalVal f.rt w v = some x := by
      obtain ⟨x, hx⟩ := value regs ok w
      exact ⟨x, by simp [evalVal, hx, Scalar.concrete]⟩
    cases term : f.block.term <;> try trivial
    all_goals rw [term] at k; exact word _ _ k
  | _ => trivial

variable {p : Platform} {d : DeviceSpec} {b : Hardware.Binding} {c : CpuId}

/-- The hardware handler never answers a call. -/
private theorem handled_ordinary {s u : Hardware.System p d} {k : CpuId}
    {req : EffectRequest} {res : EffectResponse} {l : Label}
    (h : Hardware.Handle p d b s k req res l u) : ∀ n, req ≠ .call n := by
  intro n eq
  cases h <;> first
    | cases eq
    | (unfold Hardware.request at eq; split at eq <;> cases eq)

private theorem frame {s u : Hardware.System p d} {l : Label}
    (step : (Hardware.machine p d b).step s l u) :
    (u.cpus c).control = (s.cpus c).control ∨
    (∀ fn facts reads results joins slice, check fn facts reads results joins slice = true →
      inv fn facts reads results joins slice (s.cpus c).control →
      loadStep slice reads (s.cpus c).control (u.cpus c).control →
      inv fn facts reads results joins slice (u.cpus c).control) := by
  cases step with
  | hardware h =>
    exact .inl (DMA.control_frame (base := platform p) (d := d) h c (.halted .poison)).1
  | cpu k _ run =>
    by_cases eq : k = c
    · subst k
      right
      intro fn facts reads results joins slice checked start
      cases run with
      | ret => simp [setControl, inv]
      | tau f y pc move =>
        rw [pc] at start ⊢
        have h := next_ok (Hardware.resolve (p := p) (d := d) b s c) checked start
        rw [move] at h
        -- Only a scalar call can retire without a callee.
        have called : callStep results (.running f) y := by
          intro _ _ f' g n a rest hx _ body ext
          cases hx
          simp only [answered, Bool.and_eq_true, Bool.not_eq_true'] at ext
          unfold next at move
          rw [body] at move
          have bytes : memCall a = none := Option.isNone_iff_eq_none.mp ext.1.2
          simp only [internal, privateMem, ext.1.1, bytes, Bool.or_false, Bool.false_eq_true,
            ↓reduceIte, Option.isSome_none] at move
          split at move <;> cases move
        intro load
        simp only [setControl, ↓reduceIte] at load ⊢
        exact h load called
      | vis t f req cont res l pc move handled =>
        rw [pc] at start ⊢
        have h := next_ok (Hardware.resolve (p := p) (d := d) b s c) checked start
        rw [move] at h
        have ordinary := handled_ordinary handled
        simpa [setControl] using h ordinary res
    · left
      cases run <;> simp [setControl, Ne.symm eq]
      rename_i handled
      cases handled <;> rfl

abbrev Target (p : Platform) (d : DeviceSpec) := DMA.platform (platform p) d

def loads (p : Platform) (d : DeviceSpec) (c : CpuId) (slice : Option Names := none) : Contract (Target p d) where
  pre _ := True
  post _ := True
  rely _ _ := True
  guarantee s u := loadStep slice true (s.cpus c).control (u.cpus c).control
  traceSafe _ := True

def contract (p : Platform) (d : DeviceSpec) (fn : Fn) (c : CpuId) : Contract (Target p d) where
  pre s := entry fn (s.cpus c).control
  post s := safe (s.cpus c).control
  rely _ _ := True
  guarantee _ _ := True
  traceSafe _ := True

def residual (p : Platform) (d : DeviceSpec) (b : Hardware.Binding) (c : CpuId)
    (init : Hardware.System p d) (reads : Bool) (slice : Option Names := none) : List Assumption :=
  if reads then [requiresContract (Hardware.machine p d b) init "defined load results" (loads p d c slice)]
  else []

def Verified (fn : Fn) (reads : Bool) (slice : Option Names := none) : Prop :=
  ∀ (p : Platform) (d : DeviceSpec) (b : Hardware.Binding) (c : CpuId)
    (init : Hardware.System p d), entry fn (init.cpus c).control →
    AllAssumptionsHold (residual p d b c init reads slice) →
    ContractSatisfied (Hardware.machine p d b) init (contract p d fn c)

theorem verifiedJoins (checked : check fn facts reads false joins slice = true) :
    Verified fn reads slice := by
  intro p d b c init start ledger
  refine ⟨start, fun _ _ _ _ _ => trivial, ?_, fun _ _ _ => trivial⟩
  let M := Hardware.machine p d b
  let proj := fun s : Hardware.System p d => (s.cpus c).control
  -- The implementation guarantee applies to reachable sources only.
  let R : MachineSemantics (Target p d) :=
    ⟨fun s l u => Reachable M init s ∧ M.step s l u⟩
  have run := Reachable.invariant_induction (M := M) (init := init)
    (Inv := fun s => Reachable M init s ∧ Reachable R init s)
    ⟨.refl _, .refl _⟩ (fun _ _ _ h step => ⟨h.1.step step, h.2.step ⟨h.1, step⟩⟩)
  intro s reached
  apply dispatch (fn := fn) (facts := facts) (reads := reads) (results := false)
    (joins := joins) (slice := slice)
  refine View.frameLift_sound (M := R) (Inv := inv fn facts reads false joins slice) proj
    (fun x _ y => inv fn facts reads false joins slice x → inv fn facts reads false joins slice y) ?_
    (initial start checked) (fun _ _ _ h step => step h) s (run s reached).2
  intro a l u edge
  rcases frame (c := c) (p := p) (d := d) (b := b) edge.2 with eq | move
  · exact .inl eq
  right
  intro h
  apply move fn facts reads false joins slice checked h
  intro enabled
  subst reads
  have impl : ContractSatisfied M init (loads p d c slice) := ledger.1
  exact impl.stepGuar a l u edge.1 edge.2 rfl

theorem verifiedSlice (checked : check fn facts reads false [] slice = true) :
    Verified fn reads slice :=
  verifiedJoins (joins := []) checked

theorem verified (checked : check fn facts reads = true) : Verified fn reads :=
  verifiedJoins (joins := []) (slice := none) checked

theorem Verified.discharge {name : String} {rest : List Assumption} {goal : Prop}
    {init : Hardware.System p d} (proof : Verified fn reads slice)
    (start : entry fn (init.cpus c).control)
    (caller : AllAssumptionsHold
      (requiresContract (Hardware.machine p d b) init name (contract p d fn c) :: rest) → goal)
    (h : AllAssumptionsHold (residual p d b c init reads slice ++ rest)) : goal :=
  dischargeWith caller (proof p d b c init start) h

/-! ### Calls that return

The hardware machine has no response for an external call, so execution stops
there. The machine below adds a return from any direct or indirect external
call. The callee may leave memory, devices and other processors in any state
and may return any value. It cannot rebind the SSA registers of its caller. -/

/-- The selected CPU resumes after a call. `u` is the unconstrained state left
by the callee, and `t` agrees with the caller away from the result register.
A memory intrinsic has no callee to return from: a private one runs locally and
a shared one stops. -/
inductive CallReturn (c : CpuId) :
    Hardware.System p d → Label → Hardware.System p d → Prop where
  | resume (s u : Hardware.System p d) (f : Frame) (name : Option String) (a : Call)
      (rest : List Stmt) (t : Rt)
      (pc : (s.cpus c).control = .running f)
      (body : f.block.body = ⟨name, .call a⟩ :: rest)
      (external : localCall a = false)
      (keeps : ∀ m, name ≠ some m → t.get m = f.rt.get m)
      (ordinary : memCall a = none) :
      CallReturn c s .tau (setControl u c (Effect.resume f rest t))

def returning (p : Platform) (d : DeviceSpec) (b : Hardware.Binding) (c : CpuId) :
    MachineSemantics (Target p d) :=
  ⟨fun s l u => (Hardware.machine p d b).step s l u ∨ CallReturn c s l u⟩

/-- Invocation semantics shared by the order and step-count contracts. -/
def invocation (returns : Bool) (p : Platform) (d : DeviceSpec) (b : Hardware.Binding) (c : CpuId) :=
  if returns then returning p d b c else Hardware.machine p d b

def returnResidual (p : Platform) (d : DeviceSpec) (b : Hardware.Binding) (c : CpuId)
    (init : Hardware.System p d) (reads : Bool) (slice : Option Names := none) : List Assumption :=
  if reads then [requiresContract (returning p d b c) init "defined load results" (loads p d c slice)]
  else []

def VerifiedReturning (fn : Fn) (reads : Bool) (slice : Option Names := none) : Prop :=
  ∀ (p : Platform) (d : DeviceSpec) (b : Hardware.Binding) (c : CpuId)
    (init : Hardware.System p d), entry fn (init.cpus c).control →
    AllAssumptionsHold (returnResidual p d b c init reads slice) →
    ContractSatisfied (returning p d b c) init (contract p d fn c)

def answers (p : Platform) (d : DeviceSpec) (c : CpuId) : Contract (Target p d) where
  pre _ := True
  post _ := True
  rely _ _ := True
  guarantee s u := callStep true (s.cpus c).control (u.cpus c).control
  traceSafe _ := True

/-- Selector safety on any machine whose steps refine `returning` and which
meets the contracts that the certificate relies on. -/
private theorem refined (checked : check fn facts reads results joins slice = true)
    (M : MachineSemantics (Target p d)) (init : Hardware.System p d)
    (sub : ∀ s l u, M.step s l u → (returning p d b c).step s l u)
    (start : entry fn (init.cpus c).control)
    (loaded : reads = true → ContractSatisfied M init (loads p d c slice))
    (called : results = true → ContractSatisfied M init (answers p d c)) :
    ContractSatisfied M init (contract p d fn c) := by
  refine ⟨start, fun _ _ _ _ _ => trivial, ?_, fun _ _ _ => trivial⟩
  let proj := fun s : Hardware.System p d => (s.cpus c).control
  let R : MachineSemantics (Target p d) :=
    ⟨fun s l u => Reachable M init s ∧ M.step s l u⟩
  have run := Reachable.invariant_induction (M := M) (init := init)
    (Inv := fun s => Reachable M init s ∧ Reachable R init s)
    ⟨.refl _, .refl _⟩ (fun _ _ _ h step => ⟨h.1.step step, h.2.step ⟨h.1, step⟩⟩)
  intro s reached
  apply dispatch (fn := fn) (facts := facts) (reads := reads) (results := results)
    (joins := joins) (slice := slice)
  refine View.frameLift_sound (M := R) (Inv := inv fn facts reads results joins slice) proj
    (fun x _ y =>
      inv fn facts reads results joins slice x → inv fn facts reads results joins slice y) ?_
    (initial start checked) (fun _ _ _ h step => step h) s (run s reached).2
  intro a l u edge
  rcases sub a l u edge.2 with hw | ret
  · rcases frame (c := c) (p := p) (d := d) (b := b) hw with eq | move
    · exact .inl eq
    right
    intro h
    apply move fn facts reads results joins slice checked h
    intro enabled
    exact (loaded enabled).stepGuar a l u edge.1 edge.2 rfl
  · right
    intro h
    have guar := fun on => (called on).stepGuar a l u edge.1 edge.2
    cases ret with
    | resume w f name a' rest t pc body external keeps =>
      change inv fn facts reads results joins slice (proj _) at h
      simp only [proj, pc] at h
      obtain ⟨same, xs, regs, ok, wait⟩ := h
      have answer : results = true → answered a' = true → ∀ n, name = some n →
          ∃ v, t.get n = some (.word v) := by
        intro on ans n eq
        refine guar on rfl ?_ f { f with rt := t, block := { f.block with body := rest } }
          n a' rest pc (by simp [setControl, Effect.resume]) (by rw [body, eq]) ans
        intro stuck
        simp only [setControl, ↓reduceIte, Effect.resume, pc, Control.running.injEq] at stuck
        have len := congrArg (fun g : Frame => g.block.body.length) stuck
        simp [body] at len
      simpa [proj, setControl] using returned same regs ok wait body external keeps answer

theorem verifiedReturningJoins (checked : check fn facts reads false joins slice = true) :
    VerifiedReturning fn reads slice := by
  intro p d b c init start ledger
  refine refined checked _ init (fun _ _ _ step => step) start (fun enabled => ?_)
    (fun h => nomatch h)
  subst reads
  exact ledger.1

theorem verifiedReturningSlice (checked : check fn facts reads false [] slice = true) :
    VerifiedReturning fn reads slice :=
  verifiedReturningJoins (joins := []) checked

theorem verifiedReturning (checked : check fn facts reads = true) :
    VerifiedReturning fn reads :=
  verifiedReturningJoins (joins := []) (slice := none) checked

theorem VerifiedReturning.discharge {name : String} {rest : List Assumption} {goal : Prop}
    {init : Hardware.System p d} (proof : VerifiedReturning fn reads slice)
    (start : entry fn (init.cpus c).control)
    (caller : AllAssumptionsHold
      (requiresContract (returning p d b c) init name (contract p d fn c) :: rest) → goal)
    (h : AllAssumptionsHold (returnResidual p d b c init reads slice ++ rest)) : goal :=
  dischargeWith caller (proof p d b c init start) h

/-! ### Callees with defined results

`CallReturn` allows any result register, so no contract over `returning` itself
can promise words. The premises below range over a machine `M` of callee
behaviours that refines `returning`. -/

def callResidual (M : MachineSemantics (Target p d)) (init : Hardware.System p d)
    (c : CpuId) (reads : Bool) (slice : Option Names := none) : List Assumption :=
  requiresContract M init "defined call results" (answers p d c) ::
    if reads then [requiresContract M init "defined load results" (loads p d c slice)] else []

def VerifiedDefinedCalls (fn : Fn) (reads : Bool) (slice : Option Names := none) : Prop :=
  ∀ (p : Platform) (d : DeviceSpec) (b : Hardware.Binding) (c : CpuId)
    (M : MachineSemantics (Target p d)) (init : Hardware.System p d),
    (∀ s l u, M.step s l u → (returning p d b c).step s l u) →
    entry fn (init.cpus c).control →
    AllAssumptionsHold (callResidual M init c reads slice) →
    ContractSatisfied M init (contract p d fn c)

theorem verifiedDefinedCallsJoins (checked : check fn facts reads true joins slice = true) :
    VerifiedDefinedCalls fn reads slice := by
  intro p d b c M init sub start ledger
  refine refined checked M init sub start (fun enabled => ?_) (fun _ => ledger.1)
  subst reads
  exact ledger.2.1

theorem verifiedDefinedCallsSlice (checked : check fn facts reads true [] slice = true) :
    VerifiedDefinedCalls fn reads slice :=
  verifiedDefinedCallsJoins (joins := []) checked

theorem verifiedDefinedCalls (checked : check fn facts reads true = true) :
    VerifiedDefinedCalls fn reads :=
  verifiedDefinedCallsJoins (joins := []) (slice := none) checked

theorem VerifiedDefinedCalls.discharge {name : String} {rest : List Assumption} {goal : Prop}
    {M : MachineSemantics (Target p d)} {init : Hardware.System p d}
    (proof : VerifiedDefinedCalls fn reads slice)
    (sub : ∀ s l u, M.step s l u → (returning p d b c).step s l u)
    (start : entry fn (init.cpus c).control)
    (caller : AllAssumptionsHold
      (requiresContract M init name (contract p d fn c) :: rest) → goal)
    (h : AllAssumptionsHold (callResidual M init c reads slice ++ rest)) : goal :=
  dischargeWith caller (proof p d b c M init sub start) h

/-- The returning machine restricted to callees whose results are words. -/
def answering (p : Platform) (d : DeviceSpec) (b : Hardware.Binding) (c : CpuId) :
    MachineSemantics (Target p d) :=
  ⟨fun s l u => (returning p d b c).step s l u ∧
    callStep true (s.cpus c).control (u.cpus c).control⟩

/-- The call premise is satisfiable: the restricted machine meets it. -/
theorem answering_answers (init : Hardware.System p d) :
    ContractSatisfied (answering p d b c) init (answers p d c) :=
  ⟨trivial, fun _ _ _ _ step => step.2, fun _ _ => trivial, fun _ _ _ => trivial⟩

/-- The restriction does not block a pending call: some return is still enabled. -/
theorem answering_returns {s : Hardware.System p d} {f : Frame} {name : Option String}
    {a : Call} {rest : List Stmt} (pc : (s.cpus c).control = .running f)
    (body : f.block.body = ⟨name, .call a⟩ :: rest)
    (external : localCall a = false) (ordinary : memCall a = none) :
    ∃ u, (answering p d b c).step s .tau u := by
  refine ⟨setControl s c (Effect.resume f rest (f.rt.bindResult name (.word 0))),
    .inr (.resume s s f name a rest _ pc body external ?_ ordinary), ?_⟩
  · intro m ne
    cases name with
    | none => rfl
    | some n => exact other _ (fun e => ne (congrArg some e.symm))
  · intro _ _ f' g n a' rest' hx hy hb _
    rw [pc] at hx
    cases hx
    rw [body] at hb
    cases hb
    simp only [setControl, ↓reduceIte, Effect.resume, Control.running.injEq] at hy
    subst g
    exact ⟨0, by simp [Rt.bindResult, Rt.set, Rt.get]⟩

end Solver.EndToEnd.Dispatch
