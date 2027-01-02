import Solver.Flow.Balance

/-! A resource frame for an entire set of mutually recursive functions.
Each row overapproximates the calls possible anywhere in a body. Open
effects permit arbitrary changes, including failure of the resource
interpreter. They cannot be treated as silent returns. -/
namespace Solver.EndToEnd.CallFrame
open Solver.Core Klean.Flow

structure Body where
  cfg : Cfg
  openEffects : Nat
  calls : List Nat

abbrev Graph := List Body

def silent (cfg : Cfg) : Bool := cfg.actions.all (fun a => a.2 == "ret")

/-- Dense indices in the proposed set. Each outgoing edge must stay inside. -/
def check (g : Graph) (n : Nat) : Bool :=
  g.length == n && g.all fun b =>
    (b.openEffects == 0 && silent b.cfg) && b.calls.all (· < n)

structure Point (R : Type) where
  stack : List Nat
  held : R

variable {R : Type} {g : Graph} {n : Nat}

/-- A caller can issue calls in any order and any number of times.
The empty stack denotes completion of this invocation. -/
inductive Move (g : Graph) : Point R → Point R → Prop where
  | call {i tail r b j} : g[i]? = some b → j ∈ b.calls →
      Move g ⟨i :: tail, r⟩ ⟨j :: i :: tail, r⟩
  | ret {i tail r} : Move g ⟨i :: tail, r⟩ ⟨tail, r⟩
  | unknown {i tail r y} : (∀ b, g[i]? = some b → (b.openEffects == 0 && silent b.cfg) ≠ true) →
      Move g ⟨i :: tail, r⟩ y

def intact (n : Nat) (r : R) (x : Point R) : Prop :=
  (∀ i ∈ x.stack, i < n) ∧ x.held = r

theorem preserve (ok : check g n = true) {x y : Point R} {r : R}
    (hx : intact n r x) (step : Move g x y) : intact n r y := by
  obtain ⟨len, rows⟩ := Bool.and_eq_true_iff.mp ok
  have row := List.all_eq_true.mp rows
  cases step with
  | call found edge =>
    have closed := (Bool.and_eq_true_iff.mp (row _ (List.mem_of_getElem? found))).2
    refine ⟨fun k mem => ?_, hx.2⟩
    rcases List.mem_cons.mp mem with rfl | rest
    · exact of_decide_eq_true (List.all_eq_true.mp closed _ edge)
    · exact hx.1 k rest
  | ret => exact ⟨fun i mem => hx.1 i (List.mem_cons_of_mem _ mem), hx.2⟩
  | @unknown i tail held y openRow =>
    have bound : i < g.length := by
      rw [beq_iff_eq.mp len]
      exact hx.1 i (List.mem_cons_self ..)
    exact False.elim (openRow _ (List.getElem?_eq_getElem bound)
      (Bool.and_eq_true_iff.mp (row _ (List.getElem_mem bound))).1)

variable {P : Platform} (M : MachineSemantics P) (init : MachineState P)
    (read : MachineState P → Point R)

/-- The contract covers every nested activation, including nonterminating
executions. The entry resource value need not be empty. -/
def frame (read : MachineState P → Point R) (n i : Nat) (r : R) : Contract P where
  pre s := read s = ⟨[i], r⟩
  post s := intact n r (read s)
  rely _ _ := True
  guarantee s t := (read t).held = (read s).held
  traceSafe _ := True

def residual (g : Graph) (i : Nat) (r : R) : List Assumption :=
  [⟨"invocation entry and call, return, effect and interference binding", .binaryBinding,
    read init = ⟨[i], r⟩ ∧ ∀ s l t, M.step s l t →
      read t = read s ∨ Move g (read s) (read t)⟩]

def Verified (g : Graph) (n : Nat) : Prop :=
  ∀ {P : Platform} {R : Type} (M : MachineSemantics P) (init : MachineState P)
    (read : MachineState P → Point R) (i : Nat) (r : R), i < n →
    AllAssumptionsHold (residual M init read g i r) →
    ContractSatisfied M init (frame read n i r)

theorem verified (ok : check g n = true) : Verified g n := by
  intro P R M init read i r bound ledger
  have start : read init = ⟨[i], r⟩ := ledger.1.1
  have initial : intact n r (read init) := by
    rw [start]
    exact ⟨by simpa using bound, rfl⟩
  have post := View.frameLift_sound (M := M) read (fun x _ y => Move g x y)
    ledger.1.2 initial (fun _ _ _ h step => preserve ok h step)
  exact ⟨start, fun s _ t hr step => (post t (hr.step step)).2.trans (post s hr).2.symm,
    post, fun _ _ _ => trivial⟩

private theorem neutral {cfg : Cfg} (quiet : silent cfg = true) (b : Nat)
    (h : List String) : excludesList h (actionsAt cfg b) = true ∧
      blockEffect h (actionsAt cfg b) = some h := by
  have only : ∀ a ∈ actionsAt cfg b, a = "ret" := by
    intro a mem
    obtain ⟨pair, hit, rfl⟩ := List.mem_map.mp mem
    exact beq_iff_eq.mp (List.all_eq_true.mp quiet pair (List.mem_filter.mp hit).1)
  generalize actionsAt cfg b = acts at *
  induction acts with
  | nil => exact ⟨rfl, rfl⟩
  | cons a rest ih =>
    have hr := ih (fun x hx => only x (List.mem_cons_of_mem _ hx))
    have := only a (List.mem_cons_self ..)
    subst a
    exact hr

variable (obs : MachineState P → Flow.Point) (stack : MachineState P → List Nat)

def observe (s : MachineState P) : Point (Option (List String)) :=
  ⟨stack s, (obs s).held⟩

/-- Resource preservation implements the precise block effect contract
for bodies whose only projected actions are returns. -/
theorem effects {cfg : Cfg} {i : Nat} {entry : List String} (quiet : silent cfg = true)
    (impl : ContractSatisfied M init (frame (observe obs stack) n i (some entry))) :
    ContractSatisfied M init (Flow.effects cfg obs) := by
  refine ⟨trivial, ?_, fun _ _ => trivial, fun _ _ _ => trivial⟩
  intro s l t hr step _ b _
  have keep : (obs t).held = (obs s).held := impl.stepGuar s l t hr step
  rw [keep]
  cases (obs s).held with
  | none => rfl
  | some h => exact (neutral quiet b h).2.symm

def bindings (g : Graph) (i : Nat) (cfg : Cfg) (entry : List String) : List Assumption :=
  ⟨"block entry and control-flow binding", .binaryBinding,
    obs init = ⟨some cfg.entry, some entry⟩ ∧
    ∀ s l t, M.step s l t → obs t ≠ obs s → Flow.control cfg (obs s) (obs t)⟩ ::
    residual M init (observe obs stack) g i (some entry)

def Balanced (g : Graph) (n : Nat) : Prop :=
  ∀ {P : Platform} (M : MachineSemantics P) (init : MachineState P)
    (obs : MachineState P → Flow.Point) (stack : MachineState P → List Nat)
    (i : Nat) (b : Body) (entry : List String), i < n → g[i]? = some b →
    AllAssumptionsHold (bindings M init obs stack g i b.cfg entry) →
    ContractSatisfied M init (Flow.balance b.cfg entry entry obs)

/-- For a return-only action list, the constant incoming resource list
is an invariant at every block, independent of the control-flow shape. -/
theorem silent_verified {cfg : Cfg} (quiet : silent cfg = true) (entry : List String) :
    Flow.Verified cfg entry entry := by
  intro P M init obs deps
  have start : obs init = ⟨some cfg.entry, some entry⟩ := deps.1.1
  have impl : ContractSatisfied M init (Flow.effects cfg obs) := deps.2.1
  have step : ∀ s l t, Reachable M init s → M.step s l t →
      (Flow.balance cfg entry entry obs).guarantee s t := by
    intro s l t hr edge
    by_cases same : obs t = obs s
    · exact Or.inl same
    exact Or.inr ⟨deps.1.2 _ _ _ edge same, impl.stepGuar s l t hr edge same⟩
  refine ⟨start, step, ?_, fun _ _ _ => trivial⟩
  intro s hr
  have held : (obs s).held = some entry := by
    suffices ∀ t, Reachable M init t → Reachable M init t ∧ (obs t).held = some entry from
      (this s hr).2
    apply Reachable.invariant_induction
    · exact ⟨.refl _, by rw [start]⟩
    rintro t l u ⟨ht, before⟩ edge
    refine ⟨ht.step edge, ?_⟩
    rcases step t l u ht edge with same | ⟨⟨b, pc, _⟩, update⟩
    · exact (congrArg Flow.Point.held same).trans before
    rw [update b pc, before]
    exact (neutral quiet b entry).2
  change Flow.safe cfg entry (obs s)
  unfold Flow.safe
  cases (obs s).pc with
  | none => exact held
  | some k =>
    have good := neutral quiet k entry
    exact ⟨entry, held, good.1, ⟨entry, good.2⟩, fun _ => good.2⟩

/-- One certificate covers every root and every incoming resource list.
Only control and projection bindings survive the effect discharge. -/
theorem balanced (ok : check g n = true) : Balanced g n := by
  intro P M init obs stack i b entry bound found ledger
  have row := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 b (List.mem_of_getElem? found)
  have quiet : silent b.cfg = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp row).1).2
  have impl := verified ok M init (observe obs stack) i (some entry) bound ledger.2
  exact silent_verified quiet entry M init obs
    ⟨ledger.1, effects M init obs stack quiet impl, trivial⟩

end Solver.EndToEnd.CallFrame


/-! Resource safety of recursive call graphs whose functions hold and release
resources. Each row is one function body specialised to one incoming resource
list, with a per-block annotation and the finite set of exact resource lists it
may hold at return. A call site names the callee row and one return block for
each of those exit states, so lock wrappers, release helpers, conditional
acquisition and exclusion guards that depend on a caller's holdings are all
checked exactly. The certificate is local to each row, while the theorem covers
executions of any length and recursion of any depth. Termination is not
claimed. -/
namespace Solver.EndToEnd.CallResource
open Solver.Core Klean.Flow

structure Row where
  cfg : Cfg
  inv : Inv
  entry : List String
  /-- The resource lists with which the row may return. -/
  exits : List (List String)
  /-- `(source block, callee row, return blocks)`, the latter in the order of
  the callee's `exits`. -/
  calls : List (Nat × Nat × List Nat)
  openEffects : Nat

abbrev Table := List Row

/-- A call must be entered with the holdings the callee row assumes, and for
each exit of the callee the matching return block must expect those holdings. -/
def checkCall (t : Table) (r : Row) (out : List String) (j : Nat) (ds : List Nat) : Bool :=
  match t[j]? with
  | none => false
  | some c => decide (c.entry = out) && decide (ds.length = c.exits.length) &&
      (c.exits.zip ds).all
        (fun e => decide (e.2 < r.cfg.n) && decide (invAt r.inv e.2 = some e.1))

def checkBlock (t : Table) (r : Row) (b : Nat) : Bool :=
  match invAt r.inv b with
  | none => true
  | some h =>
    excludesList h (actionsAt r.cfg b) &&
    match blockEffect h (actionsAt r.cfg b) with
    | none => false
    | some out =>
      (!isExit r.cfg b || decide (out ∈ r.exits)) &&
      (succs r.cfg b).all
        (fun d => decide (d < r.cfg.n) && decide (invAt r.inv d = some out)) &&
      r.calls.all (fun c => c.1 != b || checkCall t r out c.2.1 c.2.2)

def checkRow (t : Table) (r : Row) : Bool :=
  r.openEffects == 0 && decide (r.cfg.entry < r.cfg.n) &&
  decide (invAt r.inv r.cfg.entry = some r.entry) &&
  (List.range r.cfg.n).all (checkBlock t r)

def check (t : Table) : Bool := t.all (checkRow t)

/-- A suspended or running activation: a row, the block it executes next, and
for each of its exit states the block at which its caller then resumes. The
`block` of a suspended activation is replaced when its callee returns. -/
structure Frame where
  row : Nat
  block : Nat
  returns : List (List String × Nat)
  deriving DecidableEq

structure Point where
  stack : List Frame
  /-- `none` records a failed release; it is a state, never a blocked step. -/
  held : Option (List String)
  deriving DecidableEq

def after (r : Row) (b : Nat) (h : Option (List String)) : Option (List String) :=
  h.bind fun h => blockEffect h (actionsAt r.cfg b)

/-- Each move runs the actions of the current block, then branches, calls or
returns. A return resumes the caller at a block selected by the resources held.
A row with unmodelled effects may do anything. -/
inductive Move (t : Table) : Point → Point → Prop where
  | branch {i b d ρ tail h r} : t[i]? = some r → (b, d) ∈ r.cfg.edges →
      Move t ⟨⟨i, b, ρ⟩ :: tail, h⟩ ⟨⟨i, d, ρ⟩ :: tail, after r b h⟩
  | call {i b j ds ρ tail h r c} : t[i]? = some r → (b, j, ds) ∈ r.calls → t[j]? = some c →
      Move t ⟨⟨i, b, ρ⟩ :: tail, h⟩
        ⟨⟨j, c.cfg.entry, c.exits.zip ds⟩ :: ⟨i, b, ρ⟩ :: tail, after r b h⟩
  | finish {i b ρ h r} : t[i]? = some r → isExit r.cfg b = true →
      Move t ⟨[⟨i, b, ρ⟩], h⟩ ⟨[], after r b h⟩
  | ret {i b ρ f d tail h out r} : t[i]? = some r → isExit r.cfg b = true →
      after r b h = some out → (out, d) ∈ ρ →
      Move t ⟨⟨i, b, ρ⟩ :: f :: tail, h⟩ ⟨{ f with block := d } :: tail, some out⟩
  | unknown {i b ρ tail h r y} : t[i]? = some r → r.openEffects ≠ 0 →
      Move t ⟨⟨i, b, ρ⟩ :: tail, h⟩ y

/-- Every exit of a callee has a continuation in the suspended caller that
expects it, and every exit of the last caller is one of the final states. -/
def Chain (t : Table) (final : List (List String)) :
    List (List String) → List (List String × Nat) → List Frame → Prop
  | exits, _, [] => ∀ out ∈ exits, out ∈ final
  | exits, returns, f :: tail => ∃ r, t[f.row]? = some r ∧
      (∀ out ∈ exits, ∃ d, (out, d) ∈ returns) ∧
      (∀ out d, (out, d) ∈ returns → d < r.cfg.n ∧ invAt r.inv d = some out) ∧
      Chain t final r.exits f.returns tail

def Valid (t : Table) (final : List (List String)) (x : Point) : Prop :=
  match x.stack with
  | [] => ∃ h, x.held = some h ∧ h ∈ final
  | f :: tail => ∃ r h, t[f.row]? = some r ∧ f.block < r.cfg.n ∧
      x.held = some h ∧ invAt r.inv f.block = some h ∧
      Chain t final r.exits f.returns tail

/-- No release has failed, the pending block respects its exclusion guards and
releases only what is held, and a completed root leaves one of `final`. -/
def Safe (t : Table) (final : List (List String)) (x : Point) : Prop :=
  ∃ h, x.held = some h ∧
    match x.stack with
    | [] => h ∈ final
    | f :: _ => ∃ r, t[f.row]? = some r ∧
        excludesList h (actionsAt r.cfg f.block) = true ∧
        ∃ out, blockEffect h (actionsAt r.cfg f.block) = some out

variable {t : Table} {final : List (List String)}

private theorem row_ok (ok : check t = true) {i : Nat} {r : Row} (found : t[i]? = some r) :
    r.openEffects = 0 ∧ r.cfg.entry < r.cfg.n ∧ invAt r.inv r.cfg.entry = some r.entry ∧
      ∀ b, b < r.cfg.n → checkBlock t r b = true := by
  have row := List.all_eq_true.mp ok r (List.mem_of_getElem? found)
  simp only [checkRow, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true, List.mem_range] at row
  exact ⟨row.1.1.1, row.1.1.2, row.1.2, row.2⟩

private theorem block_ok {r : Row} {b : Nat} {h : List String}
    (pass : checkBlock t r b = true) (atBlock : invAt r.inv b = some h) :
    excludesList h (actionsAt r.cfg b) = true ∧
    ∃ out, blockEffect h (actionsAt r.cfg b) = some out ∧
      (isExit r.cfg b = true → out ∈ r.exits) ∧
      (∀ d, (b, d) ∈ r.cfg.edges → d < r.cfg.n ∧ invAt r.inv d = some out) ∧
      (∀ j d, (b, j, d) ∈ r.calls → checkCall t r out j d = true) := by
  simp only [checkBlock, atBlock, Bool.and_eq_true] at pass
  refine ⟨pass.1, ?_⟩
  have rest := pass.2
  cases effect : blockEffect h (actionsAt r.cfg b) with
  | none => simp [effect] at rest
  | some out =>
    simp only [effect, Bool.and_eq_true] at rest
    obtain ⟨⟨exit, branches⟩, calls⟩ := rest
    refine ⟨out, rfl, ?_, ?_, ?_⟩
    · intro isRet
      simpa [isRet] using exit
    · intro d edge
      have mem : d ∈ succs r.cfg b := by simp [succs, edge]
      simpa using List.all_eq_true.mp branches d mem
    · intro j d edge
      simpa using List.all_eq_true.mp calls _ edge

private theorem returns_match {r : Row} {out : List String} {j : Nat} {ds : List Nat} {c : Row}
    (good : checkCall t r out j ds = true) (callee : t[j]? = some c) :
    c.entry = out ∧ (∀ p ∈ c.exits, ∃ d, (p, d) ∈ c.exits.zip ds) ∧
      ∀ p d, (p, d) ∈ c.exits.zip ds → d < r.cfg.n ∧ invAt r.inv d = some p := by
  simp only [checkCall, callee, Bool.and_eq_true, decide_eq_true_eq] at good
  obtain ⟨⟨pre, len⟩, resume⟩ := good
  refine ⟨pre, fun p mem => ?_, fun p d mem => ?_⟩
  · have keys : (c.exits.zip ds).map Prod.fst = c.exits :=
      List.map_fst_zip (by omega)
    rw [← keys] at mem
    obtain ⟨⟨q, d⟩, found, rfl⟩ := List.mem_map.mp mem
    exact ⟨d, found⟩
  · simpa using List.all_eq_true.mp resume _ mem

theorem preserve (ok : check t = true) {x y : Point}
    (valid : Valid t final x) (move : Move t x y) : Valid t final y := by
  -- Every move leaves a non-empty stack, whose head row is certified.
  have head : ∀ {i b ρ tail h r}, t[i]? = some r → Valid t final ⟨⟨i, b, ρ⟩ :: tail, h⟩ →
      ∃ out, after r b h = some out ∧ Chain t final r.exits ρ tail ∧
        (isExit r.cfg b = true → out ∈ r.exits) ∧
        (∀ d, (b, d) ∈ r.cfg.edges → d < r.cfg.n ∧ invAt r.inv d = some out) ∧
        (∀ j ds, (b, j, ds) ∈ r.calls → checkCall t r out j ds = true) := by
    intro i b ρ tail h r found valid
    obtain ⟨r', held, found', bound, eq, atBlock, chain⟩ := valid
    obtain rfl : r = r' := Option.some.inj (found.symm.trans found')
    obtain ⟨_, out, effect, exit, branches, calls⟩ :=
      block_ok ((row_ok ok found).2.2.2 b bound) atBlock
    refine ⟨out, ?_, chain, exit, branches, calls⟩
    have eq' : h = some held := eq
    simp [after, eq', effect]
  cases move with
  | @branch i b d ρ tail h r found edge =>
    obtain ⟨out, eff, chain, _, branches, _⟩ := head found valid
    exact ⟨r, out, found, (branches d edge).1, eff, (branches d edge).2, chain⟩
  | @call i b j ds ρ tail h r c found edge callee =>
    obtain ⟨out, eff, chain, _, _, calls⟩ := head found valid
    obtain ⟨pre, total, resume⟩ := returns_match (calls j ds edge) callee
    have start := row_ok ok callee
    exact ⟨c, out, callee, start.2.1, eff, pre ▸ start.2.2.1, r, found, total, resume, chain⟩
  | @finish i b ρ h r found isRet =>
    obtain ⟨out, eff, chain, exit, _, _⟩ := head found valid
    exact ⟨out, eff, chain out (exit isRet)⟩
  | @ret i b ρ f d tail h out r found isRet effect resumed =>
    obtain ⟨_, _, chain, _, _, _⟩ := head found valid
    obtain ⟨r', found', _, matched, chain'⟩ := chain
    obtain ⟨bound, atBlock⟩ := matched out d resumed
    exact ⟨r', out, found', bound, rfl, atBlock, chain'⟩
  | @unknown i b ρ tail h r y found openRow =>
    exact False.elim (openRow (row_ok ok found).1)

theorem valid_safe (ok : check t = true) {x : Point} (valid : Valid t final x) :
    Safe t final x := by
  obtain ⟨stack, held⟩ := x
  cases stack with
  | nil => exact valid
  | cons f tail =>
    obtain ⟨r, h, found, bound, eq, atBlock, _⟩ := valid
    obtain ⟨clean, out, effect, _⟩ := block_ok ((row_ok ok found).2.2.2 _ bound) atBlock
    exact ⟨h, eq, r, found, clean, out, effect⟩

/-- A checked activation that is ready to return from a callee always has a
continuation, so the `ret` rule never excludes a reachable return. -/
theorem return_enabled (ok : check t = true) {i b : Nat} {ρ : List (List String × Nat)}
    {f : Frame} {tail : List Frame} {h : Option (List String)} {r : Row}
    (valid : Valid t final ⟨⟨i, b, ρ⟩ :: f :: tail, h⟩) (found : t[i]? = some r)
    (isRet : isExit r.cfg b = true) :
    ∃ out d, after r b h = some out ∧ (out, d) ∈ ρ := by
  obtain ⟨r', held, found', bound, eq, atBlock, chain⟩ := valid
  obtain rfl : r = r' := Option.some.inj (found.symm.trans found')
  obtain ⟨_, out, effect, exit, _, _⟩ :=
    block_ok ((row_ok ok found).2.2.2 b bound) atBlock
  obtain ⟨_, _, total, _, _⟩ := chain
  obtain ⟨d, resumed⟩ := total out (exit isRet)
  have eq' : h = some held := eq
  exact ⟨out, d, by simp [after, eq', effect], resumed⟩

def initial (i : Nat) (r : Row) : Point := ⟨[⟨i, r.cfg.entry, []⟩], some r.entry⟩

variable {P : Platform} (M : MachineSemantics P) (init : MachineState P)
    (read : MachineState P → Point)

def contract (t : Table) (i : Nat) (r : Row) : Contract P where
  pre s := read s = initial i r
  post s := Safe t r.exits (read s)
  rely _ _ := True
  guarantee s u := read u = read s ∨ Move t (read s) (read u)
  traceSafe _ := True

/-- What remains to be established about the program: the observation starts at
the root and every reachable step is covered by the call-graph moves. -/
def residual (t : Table) (i : Nat) (r : Row) : List Assumption :=
  [⟨"invocation entry and call, return, effect and interference binding", .binaryBinding,
    read init = initial i r ∧ ∀ s l u, Reachable M init s → M.step s l u →
      read u = read s ∨ Move t (read s) (read u)⟩]

def Verified (t : Table) : Prop :=
  ∀ {P : Platform} (M : MachineSemantics P) (init : MachineState P)
    (read : MachineState P → Point) (i : Nat) (r : Row), t[i]? = some r →
    AllAssumptionsHold (residual M init read t i r) →
    ContractSatisfied M init (contract read t i r)

/-- One check of the table covers every root row. -/
theorem verified (ok : check t = true) : Verified t := by
  intro P M init read i r found ledger
  have start : read init = initial i r := ledger.1.1
  have step := ledger.1.2
  have valid : ∀ s, Reachable M init s → Valid t r.exits (read s) := by
    intro s reach
    refine (Reachable.invariant_induction (M := M) (init := init)
      (Inv := fun s => Reachable M init s ∧ Valid t r.exits (read s))
      ⟨.refl _, ?_⟩ ?_ s reach).2
    · have row := row_ok ok found
      rw [start]
      exact ⟨r, r.entry, found, row.2.1, rfl, row.2.2.1, fun _ mem => mem⟩
    · intro s l u ⟨reach, before⟩ edge
      refine ⟨reach.step edge, ?_⟩
      rcases step s l u reach edge with same | move
      · rw [same]
        exact before
      · exact preserve ok before move
  exact ⟨start, fun s l u reach edge => step s l u reach edge,
    fun s reach => valid_safe ok (valid s reach), fun _ _ _ => trivial⟩

/-- A caller may consume the call-graph contract; the binding premise stays visible. -/
theorem Verified.discharge {t : Table} (proof : Verified t) {i : Nat} {r : Row}
    (found : t[i]? = some r) {name : String} {rest : List Assumption} {goal : Prop}
    (caller : AllAssumptionsHold
      (requiresContract M init name (contract read t i r) :: rest) → goal)
    (h : AllAssumptionsHold (residual M init read t i r ++ rest)) : goal :=
  dischargeWith caller (proof M init read i r found) h

end Solver.EndToEnd.CallResource
