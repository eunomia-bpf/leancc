import Solver.Certificate.InductiveBound
open Klean.Llvm
open Klean.Llvm.Effect Solver.Core Solver.Certificate.LoopBound.Direct
namespace Sample

def addr : Resolve := fun _ _ _ => some 0

def advance (v : UInt64) : Control → Option Control
  | .running f => match next addr f with
    | .tau x => some x
    | .ret w => some (.halted w)
    | .vis (.load ..) k => some (k (.word v))
    | .vis (.store ..) k | .vis (.storePoison ..) k => some (k .unit)
    | _ => none
  | _ => none

private theorem advances {x y : Control} {v : UInt64} (h : advance v x = some y) :
    Local x y := by
  cases x with
  | running f =>
    unfold advance at h
    cases eq : next addr f with
    | tau z =>
      simp only [eq, Option.some.injEq] at h
      exact h ▸ Local.tau addr eq
    | ret w =>
      simp only [eq, Option.some.injEq] at h
      exact h ▸ Local.ret addr eq
    | vis req k =>
      cases req <;> simp [eq] at h <;> subst y <;>
        exact Local.effect addr _ eq (by intro _ h; cases h)
  | _ => contradiction

def execute (v : UInt64) : Nat → Control → Option Control
  | 0, x => some x
  | n+1, x => (advance v x).bind (execute v n)

private theorem executes {x y : Control} {v : UInt64} {n : Nat}
    (h : execute v n x = some y) : Steps x n y := by
  induction n generalizing x with
  | zero =>
    simp [execute] at h
    exact h ▸ Steps.stop x
  | succ n ih =>
    obtain ⟨_, step, rest⟩ := Option.bind_eq_some_iff.mp h
    exact .step (advances step) (ih rest)

def base : Rt := { mem := Mem.empty }

/- A site witness starts at a real call instruction in a cyclic component.
Registers at that cut are supplied, not inferred to be reachable from entry. -/
def site (caller : Fn) (label symbol : String) (seed : Nat) : Option Frame := do
  let block ← caller.blocks.find? (·.label == label)
  let tail := block.body.dropWhile fun st => match st.body with
    | .call c => match c.callee with
      | .fn name => name != symbol
      | _ => true
    | _ => true
  let keys := caller.params.map Prod.fst ++ caller.blocks.flatMap fun b =>
    b.body.filterMap (·.result)
  return ⟨caller, { block with body := tail }, { base with regs := keys.map (·, .word seed) }⟩

def response (w : Nat) : EffectResponse :=
  .word w.toUInt64

def restored (dst : Option String) (w : Nat) (f : Frame) :=
  match dst with
  | none => true
  | some key => decide (f.rt.get key = some (Scalar.word w))

def plays (leaf : Fn) (cut : Option Frame) (args : List Nat) (v : UInt64)
    (m w : Nat) (dst : Option String) : Bool :=
  match cut, enter leaf args base with
  | some f, some x =>
    match next addr f, execute v m x with
    | .vis (.call name) k, some (.halted (.word ret)) =>
      match k (response w) with
      | .running r => name == leaf.name && ret == w && restored dst w r &&
          (advance v (.running r)).isSome
      | _ => false
    | _, _ => false
  | _, _ => false

def Played (leaf : Fn) (cut : Option Frame) (args : List Nat) (v : UInt64)
    (m w : Nat) (dst : Option String) :=
  ∃ f x k r y, cut = some f ∧ next addr f = .vis (.call leaf.name) k ∧
    enter leaf args base = some x ∧ Steps x m (.halted (.word w)) ∧
    k (response w) = .running r ∧ restored dst w r = true ∧
    advance v (.running r) = some y ∧ Local (.running r) y ∧
    Prefix leaf (.running f) (m+2+1) ∧
    ∀ other, Pair.Trace leaf other (.running f) (m+2+1)

private theorem played {leaf : Fn} {cut args v m w dst}
    (ok : plays leaf cut args v m w dst = true) : Played leaf cut args v m w dst := by
  unfold plays at ok
  split at ok <;> try contradiction
  rename_i f x enterEq
  split at ok <;> try contradiction
  rename_i name k ret nextEq run
  split at ok <;> try contradiction
  rename_i r reply
  simp only [Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at ok
  obtain ⟨⟨⟨rfl, rfl⟩, saved⟩, y, advanceEq⟩ := ok
  have step := advances advanceEq
  have path := executes run
  refine ⟨f, x, k, r, y, rfl, nextEq, enterEq, path, reply, saved, advanceEq, step, ?_⟩
  constructor
  · refine Prefix.pop addr nextEq enterEq path (res := response ret) (Or.inr rfl) ?_
    rw [reply]
    exact Prefix.step step (.stop _)
  · intro other
    refine Pair.Trace.pop addr (Or.inl rfl) nextEq enterEq path (res := response ret) (Or.inr rfl) ?_
    rw [reply]
    exact Pair.Trace.step step (.stop _)


def reached (fn : Fn) (inputs : List Nat) (load : UInt64) (n : Nat) (label : String) :
    Option Frame := do
  let .running f ← execute load n (← enter fn inputs base) | none
  guard (f.block.label == label)
  return f

private theorem prepend {leaf : Fn} {x y : Control} {m n : Nat}
    (steps : Steps x m y) (rest : Prefix leaf y n) : Prefix leaf x (m+n) := by
  induction steps with
  | stop => simpa using rest
  | step step _ ih =>
    rw [Nat.succ_add]
    exact .step step (ih rest)

private theorem fromEntry {caller leaf : Fn} {inputs load n label args v m w dst}
    (ok : plays leaf (reached caller inputs load n label) args v m w dst = true) :
    ∃ x, enter caller inputs base = some x ∧ Prefix leaf x (n+(m+2+1)) := by
  obtain ⟨f, _, _, _, _, cut, _, _, _, _, _, _, _, path, _⟩ := played ok
  unfold reached at cut
  cases start : enter caller inputs base with
  | none => simp [start] at cut
  | some x =>
    cases run : execute load n x with
    | none => simp [start, run] at cut
    | some y =>
      cases y <;> simp [start, run, guard] at cut
      rename_i g
      split at cut <;> simp [failure] at cut
      subst f
      exact ⟨x, rfl, prepend (executes run) path⟩
end Sample
