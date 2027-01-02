import Solver.Llvm.Memory
import Lean.Meta.Tactic.Simp.Simproc

/-!
# Executable LLVM SSA semantics over the block memory

Single-threaded, bounded-fuel evaluator for `Klean.Llvm.Fn`: integer
arithmetic with width masking, `icmp`, `select`, integer conversions,
`getelementptr` with composite layout, `load`/`store`, `alloca`, `call`
(resolved through a caller-supplied oracle), `br`/`cbr`/`switch`/`ret`.

A non-poison scalar is either a natural number masked to its declared width or a pointer
(`block`, `offset`) packed into one `Nat` (`ptrOf` / `blockOf` / `ofsOf`).
-/
namespace Klean.Llvm

abbrev Word := Nat

/-- Signed interpretation of a `w`-bit word. -/
def signedOf (w : Nat) (v : Word) : Int :=
  if v < 2 ^ (w - 1) then (v : Int) else (v : Int) - (2 ^ w : Int)

/-- Truncate an integer to a `w`-bit word. -/
def mask (w : Nat) (v : Int) : Word :=
  (v % (2 ^ w : Int)).toNat

def maskU (w : Nat) (v : Word) : Word := v % 2 ^ w

theorem masked_store_fits (w : Nat) (x : Word) :
    (maskU w x).toUInt64.toNat < 2 ^ (8 * typeSize (.i w)) := by
  have le : w ≤ 8 * typeSize (.i w) := by
    cases w <;> simp [typeSize, layout, layoutAux, tyDepth] <;> omega
  have lt := Nat.mod_lt x (Nat.pow_pos (n := w) (by decide : 0 < 2))
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by decide) le))

/-- Pack a pointer (block, byte offset) into a word. -/
def ptrOf (b ofs : Nat) : Word := b * 2 ^ 64 + ofs
def blockOf (w : Word) : Nat := w / 2 ^ 64
def ofsOf (w : Word) : Nat := w % 2 ^ 64

/-- Bit width of a type tag; pointers are 64-bit. -/
def Ty.bits : Ty → Nat
  | .i w => w
  | .ptr => 64
  | .void => 0
  | _ => 64

/-- Poison is a deferred error. Failure of the enclosing Option is immediate. -/
inductive Scalar where
  | word (v : Word)
  | poison
  deriving Repr, BEq, DecidableEq, Inhabited

def Scalar.concrete : Scalar → Option Word
  | .word x => some x
  | .poison => none

def Scalar.map (f : Word → Word) : Scalar → Scalar
  | .word x => .word (f x)
  | .poison => .poison

def Scalar.freeze (bits choice : Nat) (x : Scalar) : Scalar :=
  .word (x.concrete.getD (maskU bits choice))

theorem freeze_defined (w k : Nat) (x : Scalar) :
    ((x.freeze w k).concrete).isSome := by cases x <;> rfl

/-- The value of an aggregate member that this interpreter does not track:
any word, or poison. Each is selected by some choice. -/
def Scalar.ofChoice (k : Nat) : Scalar :=
  if k % 2 = 0 then .word (k / 2) else .poison

theorem Scalar.ofChoice_surjective (x : Scalar) : ∃ k, Scalar.ofChoice k = x := by
  cases x with
  | word v => exact ⟨2 * v, by simp [ofChoice]⟩
  | poison => exact ⟨1, rfl⟩

/-- Symbolic addresses for standalone replay. A leading digit distinguishes
lengths, then each Unicode scalar occupies 21 bits. A linked execution can
supply its own bindings, including aliases and unresolved weak symbols. -/
def symbolicGlobal (name : String) : Word :=
  ptrOf (name.toList.foldl (fun acc c => acc * 2^21 + c.toNat) 1 + 1) 0

theorem symbolicGlobal_ne_null (name : String) : symbolicGlobal name ≠ 0 := by
  unfold symbolicGlobal ptrOf
  rw [Nat.add_zero, Nat.mul_ne_zero_iff]
  exact ⟨Nat.succ_ne_zero _, Nat.ne_of_gt (Nat.two_pow_pos 64)⟩

/-- Runtime state. -/
structure Rt where
  mem : Mem
  regs : List (String × Scalar) := []
  /-- Direct SSA projections only. An aggregate cannot be consumed as a word. -/
  pairs : List (String × Scalar × Scalar) := []
  args : List Word := []
  globalAddr : String → Word := symbolicGlobal
  /-- Distinct allocation IDs carry no address ordering. For such pairs,
  this oracle supplies one replay outcome. Selector proofs quantify over
  all oracles. The default is only one witness, as for freeze choices. -/
  ptrOrder : IcmpPred → Word → Word → Bool := fun _ _ _ => false
  /-- external/call oracle: (callee name, argument words) -> result word -/
  callRet : String → List Word → Option Word := fun _ _ => none
  /-- asm oracle: asm text -> input/output words -/
  asmRet : String → List Word → Option Word := fun _ _ => none
  /-- label of the block we arrived from (for `phi`) -/
  pred : String := ""
  /-- Shared by the leading phi instructions on this dynamic block visit.
  The first phi saves the incoming register list before writing its result. -/
  phiRegs : Option (List (String × Scalar)) := none
  /-- A replay supplies one arbitrary choice per dynamic freeze or
  untracked aggregate operation. -/
  choices : Nat → Word := fun _ => 0
  cursor : Nat := 0
  /-- Block identities reserved for private storage by the embedding. It
  must establish that these allocations never escape to shared memory,
  another CPU, a device or an external call. No implicit stack exemption. -/
  privateBlocks : List Nat := []

def Rt.arrive (r : Rt) (fromLabel : String) : Rt :=
  { r with pred := fromLabel, phiRegs := none }

def Rt.phiSource (r : Rt) : Rt :=
  { r with regs := r.phiRegs.getD r.regs, phiRegs := none }

def Rt.get (r : Rt) (name : String) : Option Scalar :=
  (r.regs.find? (fun x => x.1 == name)).map Prod.snd

def Rt.set (r : Rt) (name : String) (v : Scalar) : Rt :=
  { r with regs := (name, v) :: r.regs.filter (fun x => x.1 != name) }

def Rt.setPair (r : Rt) (name : String) (v : Scalar × Scalar) : Rt :=
  { r with pairs := (name, v) :: r.pairs.filter (fun x => x.1 != name) }

def Rt.project (r : Rt) (src : Val) (idx : Nat) : Option Scalar := do
  let .reg name := src | failure
  let (_, x, y) ← r.pairs.find? (fun e => e.1 == name)
  match idx with
  | 0 => return x
  | 1 => return y
  | _ => failure

theorem Rt.project_setPair (r : Rt) (name : String) (v : Scalar × Scalar) :
    (r.setPair name v).project (.reg name) 0 = some v.1 ∧
    (r.setPair name v).project (.reg name) 1 = some v.2 := by
  simp [setPair, project]

/-- Replace one field of the 2-field pair held under `src` (a `.reg` name)
with `v`, keeping the other field. The result is stored under `name` when
given, else under `src`. Returns `none` when `src` is not a stored pair or
`idx` is outside `{0, 1}`, mirroring `Rt.project`. -/
def Rt.insertPair (r : Rt) (src : Val) (v : Scalar) (idx : Nat) (name : Option String) :
    Option Rt := do
  let .reg srcName := src | failure
  let (_, x, y) ← r.pairs.find? (fun e => e.1 == srcName)
  let pair ← match idx with
    | 0 => some (v, y)
    | 1 => some (x, v)
    | _ => none
  match name with
  | some n => return r.setPair n pair
  | none => return r.setPair srcName pair

private theorem insertPair_eq_setPair {r : Rt} {srcName : String} {v : Scalar} {idx : Nat}
    {name : Option String} {n : String} {x y : Scalar}
    (hfind : r.pairs.find? (fun e => e.1 == srcName) = some (n, x, y)) :
    r.insertPair (.reg srcName) v idx name =
      match idx, name with
      | 0, some n' => some (r.setPair n' (v, y))
      | 0, none => some (r.setPair srcName (v, y))
      | 1, some n' => some (r.setPair n' (x, v))
      | 1, none => some (r.setPair srcName (x, v))
      | _, _ => none := by
  unfold Rt.insertPair
  simp only [hfind]
  cases idx with
  | zero => cases name <;> rfl
  | succ k => cases k with
    | zero => cases name <;> rfl
    | succ _ => rfl

private theorem insertPair_preserves {r : Rt} {src : Val} {v : Scalar} {idx : Nat}
    {name : Option String} {t : Rt}
    (h : r.insertPair src v idx name = some t)
    {f : Rt → α} (hf : ∀ n : String, ∀ w : Scalar × Scalar,
      f (r.setPair n w) = f r) :
    f t = f r := by
  cases src with
  | reg n =>
    cases hfind : r.pairs.find? (fun e => e.1 == n) with
    | none => simp [Rt.insertPair, hfind] at h
    | some e =>
      obtain ⟨n', x, y⟩ := e
      rw [insertPair_eq_setPair hfind] at h
      cases idx with
      | zero => cases name <;> simp [Rt.setPair] at h ⊢ <;> rw [← h] <;> exact hf _ _
      | succ k => cases k with
        | zero => cases name <;> simp [Rt.setPair] at h ⊢ <;> rw [← h] <;> exact hf _ _
        | succ _ => simp at h
  | _ => simp [Rt.insertPair] at h

theorem Rt.insertPair_mem {r : Rt} {src : Val} {v : Scalar} {idx : Nat} {name : Option String}
    {t : Rt} (h : r.insertPair src v idx name = some t) : t.mem = r.mem :=
  insertPair_preserves h (fun n w => by cases name : n <;> rfl)

theorem Rt.insertPair_regs {r : Rt} {src : Val} {v : Scalar} {idx : Nat} {name : Option String}
    {t : Rt} (h : r.insertPair src v idx name = some t) : t.regs = r.regs :=
  insertPair_preserves h (fun n w => by rfl)

theorem Rt.insertPair_privateBlocks {r : Rt} {src : Val} {v : Scalar} {idx : Nat}
    {name : Option String} {t : Rt}
    (h : r.insertPair src v idx name = some t) : t.privateBlocks = r.privateBlocks :=
  insertPair_preserves h (fun n w => by rfl)

theorem Rt.insertPair_globalAddr {r : Rt} {src : Val} {v : Scalar} {idx : Nat}
    {name : Option String} {t : Rt}
    (h : r.insertPair src v idx name = some t) : t.globalAddr = r.globalAddr :=
  insertPair_preserves h (fun n w => by rfl)

theorem Rt.insertPair_project (r : Rt) (srcName : String) (v : Scalar) {idx : Nat}
    (hidx : idx < 2)
    (h : (r.pairs.find? (fun e => e.1 == srcName)).isSome) :
    ∃ t, r.insertPair (.reg srcName) v idx (some srcName) = some t ∧
      t.project (.reg srcName) idx = some v := by
  obtain ⟨⟨n, x, y⟩, hfind⟩ := Option.isSome_iff_exists.mp h
  have hname : n = srcName := beq_iff_eq.mp
    (List.find?_some (p := fun e : String × Scalar × Scalar => e.1 == srcName)
      (a := (n, x, y)) hfind)
  rw [hname] at hfind
  cases idx with
  | zero =>
    refine ⟨r.setPair srcName (v, y), ?_, ?_⟩
    · simp [insertPair, hfind]
    · exact (Rt.project_setPair r srcName (v, y)).1
  | succ k =>
    cases k with
    | zero =>
      refine ⟨r.setPair srcName (x, v), ?_, ?_⟩
      · simp [insertPair, hfind]
      · exact (Rt.project_setPair r srcName (x, v)).2
    | succ _ => omega

def Rt.bindResult (r : Rt) (name : Option String) (v : Scalar) : Rt :=
  match name with
  | some n => r.set n v
  | none => r

/-- Bind an arbitrary value, consuming one choice. -/
def Rt.havoc (r : Rt) (name : Option String) : Rt :=
  { r.bindResult name (Scalar.ofChoice (r.choices r.cursor)) with cursor := r.cursor + 1 }

/-- Outside freeze the compact replay takes zero as one witness for undef. -/
def evalScalar (r : Rt) (bits : Nat) : Val → Option Scalar
  | .reg n => r.get n
  | .arg i => r.args[i]?.map Scalar.word
  | .int _ v => some (.word (mask bits v))
  | .poison => some .poison
  | .glob name => some (.word (r.globalAddr name))
  | .null | .undef | .unit => some (.word 0)

/-- Only for uses that require a concrete word, including control and addresses. -/
def evalVal (r : Rt) (bits : Nat) (v : Val) : Option Word :=
  (evalScalar r bits v).bind Scalar.concrete

/-- The word a branch or switch reads: the operand at the terminator's width.
Registers and arguments are held unmasked, so this masks them as literals are. -/
def controlWord (r : Rt) (bits : Nat) (v : Val) : Option Word :=
  (evalVal r bits v).map (maskU bits)

/- A comparison or overflow bit is already within the i1 width. Generated
branch proofs rely on `simp` to drop the mask from such a guard. -/
@[simp] theorem boolWord_mod_two (p : Prop) [Decidable p] :
    (if p then 1 else 0 : Nat) % 2 = if p then 1 else 0 := by
  split <;> rfl

@[simp] theorem boolToNat_mod_two (b : Bool) : b.toNat % 2 = b.toNat := by
  cases b <;> rfl

/-- A word already within the width is read as it is. -/
theorem controlWord_of_lt {r : Rt} {bits : Nat} {v : Val} {x : Word}
    (run : evalVal r bits v = some x) (small : x < 2 ^ bits) :
    controlWord r bits v = some x := by
  simp [controlWord, run, maskU, Nat.mod_eq_of_lt small]

/-- Resolve an integer index value: a constant keeps its signed value; a
register is read from the state at the index type's width. -/
def idxVal (r : Rt) (s : GepStep) : Option Int :=
  match s.value with
  | .int _ k => some k
  | .reg _ | .arg _ => match evalVal r s.ty.bits s.value with
      | some v => some (signedOf s.ty.bits v)
      | none => none
  | .null => some 0
  | _ => none

/-- GEP over a composite type: first index scales by `allocSize elem`, later
indices descend into aggregate fields / array elements using the layout.
Null-base with a non-zero offset and out-of-block offsets are UB. -/
def gepOf (m : Mem) (elem : Ty) (base : Word) (r : Rt) (steps : List GepStep) : Option Word :=
  let startOfs := ofsOf base
  let rec loop (i : Nat) (curObj : Ty) (acc : Word) (ss : List GepStep) : Option Word :=
    match ss with
    | [] =>
        let b := blockOf acc
        let o := ofsOf acc
        if b == 0 then if o == startOfs then some acc else none
        else match m.block? b with
          | some blk => if o < blk.bytes.length then some acc else none
          | none => some acc
    | s :: rest =>
        match idxVal r s with
        | none => none
        | some vi =>
            -- A field offset is already a displacement, not an element stride.
            let step : Option (Int × Ty) := do
              if i == 0 then return (vi * allocSize elem, elem)
              match curObj with
              | .agg fields =>
                guard (vi ≥ 0)
                return (fieldOffset curObj vi.toNat, ← fields[vi.toNat]?)
              | .arr _ e => return (vi * allocSize e, e)
              | _ => failure
            match step with
            | none => none
            | some (delta, nextObj) =>
              let acc' : Word := ptrOf (blockOf acc) (mask 64 ((ofsOf acc : Int) + delta))
              loop (i + 1) nextObj acc' rest
  loop 0 elem base steps

/-- Scalar bit counts use the overloaded operand width. Vector and
unrecognized calls remain outside this fragment. -/
inductive BitCount where
  | leading | trailing | population

private def scalarWidth (name : String) : Nat :=
  let suffix := name.toList.reverse.takeWhile Char.isDigit
  suffix.reverse.foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) 0

-- Normalize the closed overload width before simplification expands
-- string decoding inside every symbolic bitvector argument.
open Lean Meta in
dsimproc ↓ reduceScalarWidth (scalarWidth _) := fun e => do
  let .lit (.strVal name) := e.appArg! | return .continue
  return .done (mkNatLit (scalarWidth name))

private def scalarName (name : String) : Option (String × Nat) := do
  -- Character lists keep literal call sites reducible in kernel replay.
  let (op, ty) ← match (name.toList.splitOn '.').map String.ofList with
    | ["llvm", op, ty] => some (op, ty)
    | ["llvm", op, "sat", ty] => some (op ++ ".sat", ty)
    | _ => none
  let w := scalarWidth name
  guard (w > 0 && ty == "i" ++ toString w)
  return (op, w)

def BitCount.decode (op : String) : Option BitCount :=
  match op with
    | "ctlz" => some BitCount.leading
    | "cttz" => some BitCount.trailing
    | "ctpop" => some BitCount.population
    | _ => none

def BitCount.parse (name : String) : Option (BitCount × Nat) := do
  let (op, w) ← scalarName name
  return (← decode op, w)

def BitCount.eval (op : BitCount) (w : Nat) (args : List Scalar) : Option Scalar :=
  match op, args with
  | .population, [x] =>
    some (x.map fun v => (List.range w).countP v.testBit)
  | .leading, [x, .word flag] | .trailing, [x, .word flag] => do
    guard (flag ≤ 1)
    let .word v := x | return .poison
    let v := maskU w v
    if v == 0 then return if flag == 1 then .poison else .word w
    return .word (if let .leading := op then w - 1 - v.log2
      else ((List.range w).find? v.testBit).getD w)
  | _, _ => none

theorem BitCount.propagate (w : Nat) (flag : Bool) :
    leading.eval w [.poison, .word flag.toNat] = some .poison ∧
    trailing.eval w [.poison, .word flag.toNat] = some .poison ∧
    population.eval w [.poison] = some .poison := by
  cases flag <;> exact ⟨rfl, rfl, rfl⟩

theorem BitCount.zero_poison (w : Nat) :
    leading.eval w [.word 0, .word 1] = some .poison ∧
    trailing.eval w [.word 0, .word 1] = some .poison := by
  simp [eval, maskU, guard]

/-- Reverse the low n groups of k bits, preserving order within each group.
This covers both bit reversal and byte order conversion. -/
def reverseGroups (k : Nat) (x : Word) : Nat → Word
  | 0 => 0
  | n + 1 => ((x >>> (k * n)) % 2^k) ||| (reverseGroups k x n <<< k)

theorem reverseGroups_bit (k x n j i : Nat) (hi : i < k) :
    (reverseGroups k x n).testBit (k * j + i) =
      (decide (j < n) && x.testBit (k * (n - 1 - j) + i)) := by
  induction n generalizing j with
  | zero => simp [reverseGroups]
  | succ n ih =>
    rw [reverseGroups, Nat.testBit_or, Nat.testBit_mod_two_pow,
      Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
    cases j with
    | zero => simp [hi, Nat.not_le.mpr hi]
    | succ j =>
      have ge : k * (j + 1) + i ≥ k := by rw [Nat.mul_succ]; omega
      rw [show k * (j + 1) + i - k = k * j + i by rw [Nat.mul_succ]; omega, ih j]
      simp [ge, Nat.not_lt.mpr ge, show n - (j + 1) = n - 1 - j by omega]

theorem reverseGroups_twice (k x n : Nat) (hk : 0 < k) :
    reverseGroups k (reverseGroups k x n) n = maskU (k * n) x := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [← Nat.div_add_mod b k, reverseGroups_bit _ _ _ _ _ (Nat.mod_lt b hk),
    reverseGroups_bit _ _ _ _ _ (Nat.mod_lt b hk), maskU, Nat.testBit_mod_two_pow]
  have hm := Nat.mod_lt b hk
  generalize b / k = j
  by_cases h : j < n
  · have lt := Nat.mul_le_mul_left k h
    rw [Nat.mul_succ] at lt
    simp [h, show n - 1 - j < n by omega,
      show n - 1 - (n - 1 - j) = j by omega, show k * j + b % k < k * n by omega]
  · have le := Nat.mul_le_mul_left k (Nat.le_of_not_lt h)
    simp [h, show ¬ k * j + b % k < k * n by omega]

inductive Reversal where
  | bits | bytes

def Reversal.decode (op : String) (w : Nat) : Option Reversal := do
  match op with
  | "bitreverse" => return .bits
  | "bswap" => guard (w % 16 == 0); return .bytes
  | _ => none

def Reversal.parse (name : String) : Option (Reversal × Nat) := do
  let (op, w) ← scalarName name
  return (← decode op w, w)

def Reversal.eval (op : Reversal) (w : Nat) (args : List Scalar) : Option Scalar := do
  let [x] := args | none
  return x.map fun v => match op with
    | .bits => reverseGroups 1 v w
    | .bytes => reverseGroups 8 v (w / 8)

theorem Reversal.propagate (op : Reversal) (w : Nat) :
    op.eval w [.poison] = some .poison := rfl

/-- Shift the concatenated operands and retain the high (left) or low
(right) half. The count is an unsigned word reduced modulo the width. -/
def funnel {w : Nat} (left : Bool) (hi lo count : BitVec w) : BitVec w :=
  let n := count.toNat % w
  if left then (hi <<< n) ||| (lo >>> (w - n))
  else (lo >>> n) ||| (hi <<< (w - n))

theorem funnel_bit {w : Nat} (left : Bool) (hi lo count : BitVec w)
    (i : Nat) (valid : i < w) :
    let n := count.toNat % w
    (funnel left hi lo count).getLsbD i =
      (hi ++ lo).getLsbD (if left then w - n + i else n + i) := by
  have lt := Nat.mod_lt count.toNat (show 0 < w by omega)
  -- The two shifted halves are disjoint, including at a zero shift.
  unfold funnel
  generalize count.toNat % w = k at lt ⊢
  simp only [BitVec.getLsbD_append]
  cases left <;> simp only [Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, valid, decide_true, Bool.true_and]
  · split
    · simp [show i < w - k by omega]
    · simp [show ¬i < w - k by omega, BitVec.getLsbD_of_ge lo (k+i) (by omega),
        show k + i - w = i - (w - k) by omega]
  · split
    · simp [show i < k by omega]
    · simp [show ¬i < k by omega, BitVec.getLsbD_of_ge lo (w-k+i) (by omega),
        show w - k + i - w = i - k by omega]

@[simp] theorem funnel_rotate {w : Nat} (left : Bool) (x count : BitVec w) :
    funnel left x x count =
      if left then x.rotateLeft count.toNat else x.rotateRight count.toNat := by
  cases left <;> rfl

/-- Compare operands at their declared width before selecting an extremum. -/
def extremum {w : Nat} (signed high : Bool) (x y : BitVec w) : BitVec w :=
  let less := if signed then x.slt y else decide (x.toNat < y.toNat)
  if less == high then y else x

theorem extremum_value {w : Nat} (signed high : Bool) (x y : BitVec w) :
    let value := fun a : BitVec w => if signed then a.toInt else (a.toNat : Int)
    value (extremum signed high x y) =
      if high then max (value x) (value y) else min (value x) (value y) := by
  cases signed <;> cases high <;>
    simp [extremum, Bool.eq_false_iff, BitVec.slt_iff_toInt_lt] <;>
    split <;> omega

@[simp] theorem extremum_toNat {w : Nat} (signed high : Bool) (x y : BitVec w) :
    let value := fun a : BitVec w => if signed then a.toInt else (a.toNat : Int)
    (extremum signed high x y).toNat =
      if (if high then value y < value x else value x < value y) then x.toNat else y.toNat := by
  cases signed <;> cases high <;> simp [extremum, Bool.eq_false_iff, BitVec.slt_iff_toInt_lt]
  all_goals split <;> split <;> try rfl
  all_goals first | omega | (congr 1; exact BitVec.eq_of_toInt_eq (by omega))

/-- Add or subtract at the declared width, then clamp the exact result to
the unsigned or signed range of that width. -/
def saturate {w : Nat} (signed minus : Bool) (x y : BitVec w) : BitVec w :=
  if signed then
    let z := if minus then x.toInt - y.toInt else x.toInt + y.toInt
    .ofInt w (max (-(2^(w-1) : Int)) (min (2^(w-1) - 1) z))
  else .ofNat w (if minus then x.toNat - y.toNat else min (2^w - 1) (x.toNat + y.toNat))

theorem saturate_unsigned {w : Nat} (minus : Bool) (x y : BitVec w) :
    ((saturate false minus x y).toNat : Int) =
      max 0 (min (2^w - 1) (if minus then (x.toNat : Int) - y.toNat
        else (x.toNat : Int) + y.toNat)) := by
  have hx := x.isLt
  have hy := y.isLt
  have size : (2^w : Int) = ↑(2^w : Nat) := by simp
  rw [size]
  cases minus <;>
    simp only [saturate, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat]
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem saturate_signed {w : Nat} (pos : 0 < w) (minus : Bool) (x y : BitVec w) :
    (saturate true minus x y).toInt =
      max (-(2^(w-1) : Int)) (min (2^(w-1) - 1)
        (if minus then x.toInt - y.toInt else x.toInt + y.toInt)) := by
  have size : 2^w = 2 * 2^(w-1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  have half : (2^(w-1) : Int) = ↑(2^(w-1) : Nat) := by simp
  have positive : 0 < 2^(w-1) := Nat.two_pow_pos _
  simp only [saturate, ↓reduceIte, BitVec.toInt_ofInt]
  apply Int.bmod_eq_of_le <;> rw [half, size] <;> omega

/-- One decoder for concrete evaluation, private replay and effect dispatch.
Only exact scalar overloads can avoid an external response. -/
inductive ScalarOp where
  | count (kind : BitCount)
  | reverse (kind : Reversal)
  | funnelShift (left : Bool)
  | limit (signed high : Bool)
  | abs
  | saturate (signed minus : Bool)

def ScalarOp.parse (name : String) : Option (ScalarOp × Nat) := do
  let (op, w) ← scalarName name
  let kind ← match op with
    | "fshl" => some (.funnelShift true)
    | "fshr" => some (.funnelShift false)
    | "umin" => some (.limit false false)
    | "umax" => some (.limit false true)
    | "smin" => some (.limit true false)
    | "smax" => some (.limit true true)
    | "abs" => some .abs
    | "uadd.sat" => some (.saturate false false)
    | "usub.sat" => some (.saturate false true)
    | "sadd.sat" => some (.saturate true false)
    | "ssub.sat" => some (.saturate true true)
    | _ => (BitCount.decode op).map ScalarOp.count <|>
        (Reversal.decode op w).map ScalarOp.reverse
  return (kind, w)

def ScalarOp.eval (op : ScalarOp) (w : Nat) (args : List Scalar) : Option Scalar :=
  match op, args with
  | .count k, xs => k.eval w xs
  | .reverse k, xs => k.eval w xs
  | .funnelShift left, [.word a, .word b, .word n] =>
    some (.word (funnel left (BitVec.ofNat w a) (.ofNat w b) (.ofNat w n)).toNat)
  | .funnelShift _, [_, _, _] => some .poison
  | .limit signed high, [.word a, .word b] =>
    some (.word (extremum signed high (BitVec.ofNat w a) (.ofNat w b)).toNat)
  | .limit .., [_, _] => some .poison
  | .saturate signed minus, [.word a, .word b] =>
    some (.word (Klean.Llvm.saturate signed minus (BitVec.ofNat w a) (.ofNat w b)).toNat)
  | .saturate .., [_, _] => some .poison
  | .abs, [a, .word flag] => do
    guard (flag ≤ 1)
    let .word x := a | return .poison
    let v := BitVec.ofNat w x
    return if flag == 1 && v == BitVec.intMin w then .poison else .word v.abs.toNat
  | _, _ => none

/-- With word inputs, a successful evaluation produces a word. The operation
can still fail to evaluate, for example on an argument list of the wrong length. -/
def ScalarOp.preservesWords : ScalarOp → Bool
  | .count .population | .reverse _ | .limit .. | .funnelShift _ | .saturate .. => true
  | _ => false

theorem ScalarOp.word_of_eval {op : ScalarOp} {w : Nat} {xs : List Word} {v : Scalar}
    (known : op.preservesWords = true) (run : op.eval w (xs.map Scalar.word) = some v) :
    ∃ x, v = .word x := by
  cases op with
  | count k =>
    cases k <;> try contradiction
    match xs with
    | [x] => cases run; exact ⟨_, rfl⟩
    | [] | _ :: _ :: _ => contradiction
  | reverse k =>
    match xs with
    | [x] => cases run; exact ⟨_, rfl⟩
    | [] | _ :: _ :: _ => contradiction
  | limit =>
    match xs with
    | [x,y] => cases run; exact ⟨_, rfl⟩
    | [] | [_] | _ :: _ :: _ :: _ => contradiction
  | funnelShift =>
    match xs with
    | [x,y,z] => cases run; exact ⟨_, rfl⟩
    | [] | [_] | [_,_] | _ :: _ :: _ :: _ :: _ => contradiction
  | abs => contradiction
  | saturate =>
    match xs with
    | [x,y] => cases run; exact ⟨_, rfl⟩
    | [] | [_] | _ :: _ :: _ :: _ => contradiction

theorem ScalarOp.propagate (w : Nat) (a b : Scalar) (dir high : Bool) :
    (funnelShift dir).eval w [.poison, a, b] = some .poison ∧
    (funnelShift dir).eval w [a, .poison, b] = some .poison ∧
    (funnelShift dir).eval w [a, b, .poison] = some .poison ∧
    (limit dir high).eval w [.poison, a] = some .poison ∧
    (limit dir high).eval w [a, .poison] = some .poison ∧
    abs.eval w [.poison, .word high.toNat] = some .poison ∧
    (saturate dir high).eval w [.poison, a] = some .poison ∧
    (saturate dir high).eval w [a, .poison] = some .poison := by
  cases a <;> cases b <;> cases high <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem ScalarOp.abs_poison {w : Nat} (x : BitVec w) (flag : Bool) :
    abs.eval w [.word x.toNat, .word flag.toNat] = some .poison ↔
      flag = true ∧ x = BitVec.intMin w := by
  cases flag <;> simp [eval, guard]

def intrinsic (name : String) (args : List Word) : Option Word := do
  let (op, w) ← ScalarOp.parse name
  (← op.eval w (args.map Scalar.word)).concrete

def scalarCall (c : Call) : Option (ScalarOp × Nat) :=
  match c.callee with
  | .fn n => ScalarOp.parse n
  | _ => none

def countCall (c : Call) : Option (BitCount × Nat) := do
  let (.count op, w) ← scalarCall c | none
  return (op, w)

def reversalCall (c : Call) : Option (Reversal × Nat) := do
  let (.reverse op, w) ← scalarCall c | none
  return (op, w)

/-- Concrete projection for arithmetic certificates. Both poison and immediate
failure lack a word. Execution distinguishes them in evalBinary. -/
def evalBinop (op : BinOp) (fl : Flags) (m : Nat) (x y : Word) : Option Word :=
  let lhs := BitVec.ofNat m x
  let rhs := BitVec.ofNat m y
  let x := lhs.toNat
  let y := rhs.toNat
  let sx := signedOf m x
  let sy := signedOf m y
  let smin : Int := -(2 ^ (m - 1) : Int)
  let smax : Int := 2 ^ (m - 1) - 1
  match op with
  | .add =>
      if fl.nuw && ¬(x + y < 2 ^ m) then none
      else if fl.nsw && ¬(smin ≤ sx + sy ∧ sx + sy ≤ smax) then none
      else some (maskU m (x + y))
  | .sub =>
      if fl.nuw && ¬(y ≤ x) then none
      else if fl.nsw && ¬(smin ≤ sx - sy ∧ sx - sy ≤ smax) then none
      else some (maskU m (x + 2 ^ m - y))
  | .mul =>
      if fl.nuw && ¬(x * y < 2 ^ m) then none
      else if fl.nsw && ¬(smin ≤ sx * sy ∧ sx * sy ≤ smax) then none
      else some (maskU m (x * y))
  | .and => some (lhs &&& rhs).toNat
  | .or => if fl.disjoint && (x &&& y) != 0 then none else some (lhs ||| rhs).toNat
  | .xor => some (lhs ^^^ rhs).toNat
  | .shl =>
      if y ≥ m then none
      else if fl.nuw && x * 2 ^ y ≥ 2 ^ m then none
      else if fl.nsw && ¬(smin ≤ sx * 2 ^ y ∧ sx * 2 ^ y ≤ smax) then none
      else some (maskU m (x * 2 ^ y))
  | .lshr =>
      if y ≥ m then none
      else if fl.exact && ¬(x % 2 ^ y = 0) then none
      else some (x / 2 ^ y)
  | .ashr =>
      if y ≥ m then none
      else if fl.exact && ¬(x % 2 ^ y = 0) then none
      else some (mask m (Int.fdiv sx (2 ^ y : Int)))
  | .udiv =>
      if y == 0 || (fl.exact && x % y != 0) then none else some (x / y)
  | .urem =>
      if y == 0 then none else some (x % y)
  | .sdiv =>
      if sy = 0 then none
      else if sx = smin ∧ sy = -1 then none
      else if fl.exact && sx.tmod sy != 0 then none
      else some (mask m (Int.tdiv sx sy))
  | .srem =>
      if sy = 0 then none
      else if sx = smin ∧ sy = -1 then none
      else some (mask m (sx - Int.tdiv sx sy * sy))

/-- Keep deferred failures inside the scalar even for symbolic operands.
Use only for operations without immediate undefined behavior. -/
def deferred (op : BinOp) (fl : Flags) (m : Nat) : Scalar → Scalar → Scalar
  | .word x, .word y => ((evalBinop op fl m x y).map Scalar.word).getD .poison
  | _, _ => .poison

def signedDivision : BinOp → Bool
  | .sdiv | .srem => true
  | _ => false

/-- A poisoned divisor is immediate UB, and so is a signed division of a
poisoned dividend by minus one, since the dividend may stand for the minimum
signed value. An inexact division with a valid divisor produces poison, as do
invalid shifts and wrap flag violations. -/
def evalBinary (op : BinOp) (fl : Flags) (m : Nat) (a b : Scalar) : Option Scalar :=
  match op with
  | .udiv | .sdiv | .urem | .srem =>
    match a, b with
    | .word x, .word y =>
      match evalBinop op fl m x y with
      | some v => some (.word v)
      | none => if (evalBinop op {} m x y).isSome then some .poison else none
    | _, .poison => none
    | .poison, .word y =>
      if maskU m y == 0 || (signedDivision op && signedOf m (maskU m y) == -1) then none
      else some .poison
  | _ => some (deferred op fl m a b)

namespace OverflowOp

def binary : OverflowOp → BinOp
  | .add => .add
  | .sub => .sub
  | .mul => .mul

def wrapped {w : Nat} (op : OverflowOp) (x y : BitVec w) : BitVec w :=
  match op with
  | .add => x + y
  | .sub => x - y
  | .mul => x * y

def overflow {w : Nat} (op : OverflowOp) (signed : Bool) (x y : BitVec w) : Bool :=
  match op, signed with
  | .add, false => x.uaddOverflow y
  | .add, true => x.saddOverflow y
  | .sub, false => x.usubOverflow y
  | .sub, true => x.ssubOverflow y
  | .mul, false => x.umulOverflow y
  | .mul, true => x.smulOverflow y

/-- Both projections remain defined on overflow. Poison inputs affect both. -/
def eval (op : OverflowOp) (signed : Bool) (w : Nat) : Scalar → Scalar → Scalar × Scalar
  | .word a, .word b =>
    let x := BitVec.ofNat w a
    let y := BitVec.ofNat w b
    (.word (op.wrapped x y).toNat, .word (op.overflow signed x y).toNat)
  | _, _ => (.poison, .poison)

theorem propagate (op : OverflowOp) (signed : Bool) (w : Nat) (v : Scalar) :
    op.eval signed w .poison v = (.poison, .poison) ∧
    op.eval signed w v .poison = (.poison, .poison) := by
  cases v <;> exact ⟨rfl, rfl⟩

/-- Replacing checked arithmetic by a no-wrap operation is valid on the
success edge. On the other edge that operation would produce poison. -/
theorem flagged {w : Nat} (op : OverflowOp) (signed : Bool) (x y : BitVec w) :
    evalBinary op.binary {nsw := signed, nuw := !signed} w (.word x.toNat) (.word y.toNat) =
      some (if op.overflow signed x y then .poison else .word (op.wrapped x y).toNat) := by
  have cast (z : BitVec w) : signedOf w z.toNat = z.toInt := by
    simp [signedOf, BitVec.toInt_eq_msb_cond, BitVec.msb_eq_decide, ← Nat.not_lt]
  have sub : x.toNat + 2^w - y.toNat = 2^w - y.toNat + x.toNat := by
    have := y.isLt
    omega
  cases op <;> cases signed <;>
    simp [sub, binary, overflow, wrapped, evalBinary, deferred, evalBinop, cast, maskU,
      BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul,
      BitVec.uaddOverflow, BitVec.usubOverflow, BitVec.umulOverflow,
      BitVec.saddOverflow, BitVec.ssubOverflow, BitVec.smulOverflow] <;>
    split <;> first | rfl | (split <;> first | rfl | omega)

/-- Testing the actual result flag recovers the no-wrap value for all
operands, including pre-existing poison and words wider than the operation. -/
theorem recover (op : OverflowOp) (signed : Bool) (w : Nat) (a b : Scalar) :
    let pair := op.eval signed w a b
    evalBinary op.binary {nsw := signed, nuw := !signed} w a b =
      some (if pair.2 = .word 0 then pair.1 else .poison) := by
  cases a <;> cases b
  case word.word x y =>
    have h := flagged op signed (BitVec.ofNat w x) (BitVec.ofNat w y)
    have narrow (z : Nat) : BitVec.ofNat w (BitVec.ofNat w z).toNat = BitVec.ofNat w z :=
      by apply BitVec.eq_of_toNat_eq; simp
    cases op <;> simp only [binary, evalBinary, deferred, evalBinop, narrow] at h ⊢
    all_goals
      rw [h]
      simp [eval, Bool.toNat]
      split <;> simp_all
  all_goals cases op <;> rfl

end OverflowOp

theorem overflow_is_poison (op : BinOp) (fl : Flags) (w x y : Nat)
    (arith : op = .add ∨ op = .sub ∨ op = .mul ∨ op = .shl)
    (h : evalBinop op fl w x y = none) :
    evalBinary op fl w (.word x) (.word y) = some .poison := by
  simp only [evalBinary, deferred, h]
  rcases arith with rfl | rfl | rfl | rfl <;> rfl

/-- The overlap test is on the instruction width, even for wider host words. -/
theorem disjoint_result (m x y : Nat) :
    evalBinary .or { disjoint := true } m (.word x) (.word y) =
      some (if (maskU m x &&& maskU m y) = 0 then .word (maskU m x ||| maskU m y)
            else .poison) := by
  simp [evalBinary, deferred, evalBinop, maskU, BitVec.toNat_or]
  split <;> simp_all

/-- The sign promise applies to the source width before extension. -/
def evalZext (fw tw : Bits) (nneg : Bool) (v : Scalar) : Scalar :=
  if nneg then
    match v with
    | .poison => .poison
    | .word x =>
      if maskU fw x < 2^(fw - 1) then .word (maskU tw (maskU fw x)) else .poison
  else v.map (maskU tw ∘ maskU fw)

theorem nneg_result {w : Nat} (x : BitVec w) (tw : Bits) :
    evalZext w tw true (.word x.toNat) =
      if x.msb then .poison else .word (x.setWidth tw).toNat := by
  simp [evalZext, maskU, BitVec.msb_eq_decide, ← Nat.not_lt, BitVec.toNat_setWidth]

/-- A packed word has an integer address only when it carries no block tag.
Allocations and symbolic globals have no modeled address, so there is no
result rather than a truncated offset. -/
def evalPtrtoint (tw : Bits) : Scalar → Option Scalar
  | .poison => some .poison
  | .word x => if x < 2 ^ 64 then some (.word (maskU tw x)) else none

theorem ptrtoint_tagged (tw : Bits) {b : Nat} (ofs : Nat) (tagged : b ≠ 0) :
    evalPtrtoint tw (.word (ptrOf b ofs)) = none := by
  have large : ¬ ptrOf b ofs < 2 ^ 64 := by
    have := Nat.le_mul_of_pos_left (2 ^ 64) (Nat.pos_of_ne_zero tagged)
    exact Nat.not_lt.mpr (Nat.le_trans this (Nat.le_add_right ..))
  simp [evalPtrtoint, large]

/-- Unsigned truncation may discard only zeros. Signed truncation must
preserve the signed value, including the sign bit of the narrow result. -/
def evalTrunc (fw tw : Bits) (fl : Flags) : Scalar → Scalar
  | .poison => .poison
  | .word v =>
    let x := maskU fw v
    let y := maskU tw x
    if (fl.nuw && x != y) || (fl.nsw && signedOf fw x != signedOf tw y)
    then .poison else .word y

theorem trunc_defined_iff (fw tw : Bits) (fl : Flags) (v : Word) :
    let x := maskU fw v
    (evalTrunc fw tw fl (.word v)).concrete = some (maskU tw x) ↔
      (fl.nuw = true → x < 2 ^ tw) ∧
      (fl.nsw = true → signedOf fw x = signedOf tw (maskU tw x)) := by
  intro x
  have eq : x = maskU tw x ↔ x < 2 ^ tw := by
    constructor
    · intro h
      exact h.symm ▸ (show maskU tw x < 2 ^ tw from Nat.mod_lt x (Nat.pow_pos (by decide : 0 < 2)))
    · exact fun h => (Nat.mod_eq_of_lt h).symm
  rw [← eq]
  simp [evalTrunc, x]
  split <;> simp [Scalar.concrete] <;> grind

/-- Integer comparisons operate on the low bits only. -/
@[simp] def compareInt (pred : IcmpPred) (m x y : Nat) : Bool :=
  let x := maskU m x
  let y := maskU m y
  match pred with
  | .eq => x == y
  | .ne => x != y
  | .ult => x < y
  | .ule => x ≤ y
  | .ugt => x > y
  | .uge => x ≥ y
  | .slt => signedOf m x < signedOf m y
  | .sle => signedOf m x ≤ signedOf m y
  | .sgt => signedOf m x > signedOf m y
  | .sge => signedOf m x ≥ signedOf m y

/-- Equality uses both components of a packed pointer. Only within a
single block can the offset order determine the comparison directly. -/
def comparePtr (order : IcmpPred → Word → Word → Bool) (pred : IcmpPred) (x y : Word) : Bool :=
  match pred with
  | .eq => x == y
  | .ne => x != y
  | _ => if blockOf x == blockOf y then compareInt pred 64 x y else order pred x y

@[simp] def compareWords (order : IcmpPred → Word → Word → Bool)
    (pred : IcmpPred) (ty : IcmpType) (x y : Word) : Bool :=
  match ty with
  | .int w => compareInt pred (if w == 0 then 32 else w) x y
  | .ptr => comparePtr order pred x y

/-- Both operands have the same sign bit at width `w`. -/
def sameSign (w : Nat) (x y : Word) : Bool :=
  (maskU w x).testBit (w - 1) == (maskU w y).testBit (w - 1)

/-- With equal sign bits the signed and unsigned orders agree. -/
theorem compareInt_signed_of_sameSign {w : Nat} {x y : Word} (positive : 0 < w)
    (same : sameSign w x y = true) :
    compareInt .slt w x y = compareInt .ult w x y ∧
    compareInt .sle w x y = compareInt .ule w x y ∧
    compareInt .sgt w x y = compareInt .ugt w x y ∧
    compareInt .sge w x y = compareInt .uge w x y := by
  have split : 2 ^ w = 2 ^ (w - 1) * 2 := by
    rw [← Nat.pow_succ]; congr 1; omega
  have high : ∀ v : Nat, v < 2 ^ w → v.testBit (w - 1) = decide (2 ^ (w - 1) ≤ v) := by
    intro v small
    by_cases top : 2 ^ (w - 1) ≤ v
    · have one : v / 2 ^ (w - 1) = 1 :=
        Nat.div_eq_of_lt_le (by omega) (by omega)
      simp [Nat.testBit_eq_decide_div_mod_eq, one, top]
    · simp [Nat.testBit_lt_two_pow (Nat.lt_of_not_le top), top]
  have hx : maskU w x < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hy : maskU w y < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos _)
  unfold sameSign at same
  rw [beq_iff_eq, high _ hx, high _ hy, decide_eq_decide] at same
  have order : ∀ u v : Nat, (2 ^ (w - 1) ≤ u ↔ 2 ^ (w - 1) ≤ v) →
      (signedOf w u < signedOf w v ↔ u < v) ∧ (signedOf w u ≤ signedOf w v ↔ u ≤ v) := by
    intro u v sides
    unfold signedOf
    have whole : (2 : Int) ^ w = ((2 ^ (w - 1) : Nat) : Int) * 2 := by
      exact_mod_cast split
    rw [whole]
    generalize 2 ^ (w - 1) = half at sides ⊢
    by_cases low : u < half
    · have other : v < half :=
        Nat.lt_of_not_le fun top => Nat.not_le_of_lt low (sides.mpr top)
      rw [ite_eq_left low, ite_eq_left other]
      omega
    · have top := Nat.le_of_not_lt low
      have other := sides.mp top
      rw [ite_eq_right low, ite_eq_right (Nat.not_lt_of_le other)]
      omega
  have forward := order _ _ same
  have backward := order _ _ same.symm
  simp only [compareInt, gt_iff_lt, ge_iff_le, forward.1, forward.2, backward.1, backward.2,
    and_self]

/-- These intrinsics write a `va_list` object. No variadic argument model
supplies its bytes, so the word evaluator gives no result for them. -/
def writesVarList (callee : String) : Bool :=
  "llvm.va_start".toList.isPrefixOf callee.toList ||
    "llvm.va_copy".toList.isPrefixOf callee.toList

inductive MemIntrinsic where
  | set | copy | move
  deriving DecidableEq

/-- Only default-address-space overloads have byte semantics. The second
component is the width of the length operand. -/
def MemIntrinsic.parse (name : String) : Option (MemIntrinsic × Nat) := do
  let (op, ty) ← match (name.toList.splitOn '.').map String.ofList with
    | ["llvm", "memset", "p0", ty] => some (MemIntrinsic.set, ty)
    | ["llvm", "memset", "inline", "p0", ty] => some (.set, ty)
    | ["llvm", "memcpy", "p0", "p0", ty] => some (.copy, ty)
    | ["llvm", "memcpy", "inline", "p0", "p0", ty] => some (.copy, ty)
    | ["llvm", "memmove", "p0", "p0", ty] => some (.move, ty)
    | _ => none
  match ty with
  | "i32" => return (op, 32)
  | "i64" => return (op, 64)
  | _ => none

/-- Every callee in the `llvm.mem` namespace writes memory or is unknown, so
none may fall through to the void-call case. -/
def isMemName (name : String) : Bool := "llvm.mem".toList.isPrefixOf name.toList

def memCall (c : Call) : Option String :=
  match c.callee with
  | .fn n => if isMemName n then some n else none
  | _ => none

/-- A literal operand records its declared width. Other operands do not, so
the extractor checks their types. -/
def Val.literalFits (width : Nat) : Val → Bool
  | .int bits _ => bits == width
  | _ => true

/-- An integer literal is never a pointer operand. -/
def Val.literalPointer : Val → Bool
  | .int .. => false
  | _ => true

/-- The literal operands of a memory intrinsic agree with its overload. -/
def MemIntrinsic.literalsFit (op : MemIntrinsic) (w : Nat) (dst src len volatile : Val) : Bool :=
  dst.literalPointer && (if op = .set then src.literalFits 8 else src.literalPointer) &&
    len.literalFits w && volatile.literalFits 1

/-- Memory after a memory intrinsic. Literal operands must have the overload's
types. Pointers, length and volatile flag must be
defined. A zero length accesses nothing. `memcpy` ranges must be equal or
disjoint; `memmove` has no such condition. -/
def applyMem (r : Rt) (name : String) (args : List Val) : Option Mem := do
  let (op, w) ← MemIntrinsic.parse name
  let [dst, src, len, volatile] := args | none
  guard (op.literalsFit w dst src len volatile)
  let d ← evalVal r 64 dst
  let n ← evalVal r w len
  let v ← evalVal r 1 volatile
  guard (v = 0)
  match op with
  | .set =>
    let v ← evalScalar r 8 src
    if n = 0 then return r.mem
    r.mem.fill (blockOf d) (ofsOf d) n <| match v with
      | .word x => (UInt8.ofNat x, true, false)
      | .poison => (0, true, true)
  | .copy | .move =>
    let s ← evalVal r 64 src
    if n = 0 then return r.mem
    guard (op = .move ∨ blockOf d ≠ blockOf s ∨ ofsOf d = ofsOf s ∨
      ofsOf d + n ≤ ofsOf s ∨ ofsOf s + n ≤ ofsOf d)
    r.mem.copy (blockOf d) (ofsOf d) (blockOf s) (ofsOf s) n

/-- The object named by an `llvm.lifetime.start` or `llvm.lifetime.end` marker.
The pointer is the last argument, with or without the older size argument. The
declared return type is ignored: extraction records one for void calls too. -/
def lifetimeMarker (c : Call) : Option Val :=
  match c.callee with
  | .fn n =>
    if "llvm.lifetime.start".toList.isPrefixOf n.toList ||
      "llvm.lifetime.end".toList.isPrefixOf n.toList
    then c.args.getLast? else none
  | _ => none

/-- The void calls the word evaluator may step over without a callee model:
debug intrinsics, alias scope declarations, `va_end` and `llvm.assume` with a
true condition. Lifetime markers and memory intrinsics are modeled before this. -/
def skipsVoid (callee : Callee) (args : List Scalar) : Bool :=
  match callee with
  | .fn n =>
    if n == "llvm.assume" then
      match args with
      | [.word v] => maskU 1 v == 1
      | _ => false
    else "llvm.dbg.".toList.isPrefixOf n.toList ||
      n == "llvm.experimental.noalias.scope.decl" ||
      "llvm.va_end".toList.isPrefixOf n.toList
  | _ => false

/-- No memory intrinsic is also a lifetime marker. -/
theorem lifetimeMarker_of_memCall {c : Call} {n} (h : memCall c = some n) :
    lifetimeMarker c = none := by
  cases callee : c.callee with
  | fn m =>
    have mem : "llvm.mem".toList.isPrefixOf m.toList = true := by
      cases test : isMemName m with
      | false => simp [memCall, callee, test] at h
      | true => exact test
    have other : ∀ p : List Char, p.isPrefixOf m.toList = true → "llvm.mem".toList.length ≤ p.length →
        "llvm.mem".toList.isPrefixOf p = true := fun p hp len =>
      List.isPrefixOf_iff_prefix.mpr (List.prefix_of_prefix_length_le
        (List.isPrefixOf_iff_prefix.mp mem) (List.isPrefixOf_iff_prefix.mp hp) len)
    simp only [lifetimeMarker, callee]
    split
    case isFalse => rfl
    case isTrue marker =>
      rcases Bool.or_eq_true_iff.mp marker with start | stop
      · exact absurd (other _ start (by decide)) (by decide)
      · exact absurd (other _ stop (by decide)) (by decide)
  | asm text args => simp [memCall, callee] at h
  | indirect target => simp [memCall, callee] at h
/-- Apply one non-terminator instruction, binding its result register. -/
def applyInstr (r : Rt) (name : Option String) (i : Instr) : Option Rt := do
  let bind := r.bindResult name
  match i with
  | .checked op signed w a b =>
      guard (0 < w)
      let pair := op.eval signed w (← evalScalar r w a) (← evalScalar r w b)
      return r.setPair (← name) pair
  | .binop op fl w a b =>
      let m := if w == 0 then 32 else w
      return bind (← evalBinary op fl m (← evalScalar r m a) (← evalScalar r m b))
  | .icmp pred w a b =>
      let m : Nat := if w == 0 then 32 else w
      match ← evalScalar r m a, ← evalScalar r m b with
      | .word x, .word y =>
        return bind (.word (if compareWords r.ptrOrder pred w x y then 1 else 0))
      | _, _ => return bind .poison
  | .icmpSameSign pred w a b =>
      let m : Nat := if w == 0 then 32 else w
      match ← evalScalar r m a, ← evalScalar r m b with
      | .word x, .word y =>
        return bind (if sameSign m x y then .word (if compareInt pred m x y then 1 else 0)
          else .poison)
      | _, _ => return bind .poison
  | .select c ty t f =>
      match ← evalScalar r 1 c with
      | .poison =>
        -- SSA operands must exist even when the choice between them is poison.
        let _ ← evalScalar r ty.bits t
        let _ ← evalScalar r ty.bits f
        return bind .poison
      | .word cv =>
        -- Keep the choice inside the word for symbolic conditions. A missing
        -- or poisoned unchosen operand must not affect the selected value.
        match evalScalar r ty.bits t, evalScalar r ty.bits f with
        | some (.word a), some (.word b) => return bind (.word (if maskU 1 cv != 0 then a else b))
        | a, b => return bind (← if maskU 1 cv != 0 then a else b)
  | .zext fw tw v nneg => return bind (evalZext fw tw nneg (← evalScalar r fw v))
  | .sext fw tw v => return bind ((← evalScalar r fw v).map (mask tw ∘ signedOf fw))
  | .ptrtoint tw v => return bind (← evalPtrtoint tw (← evalScalar r 64 v))
  | .trunc fw tw v fl => return bind (evalTrunc fw tw fl (← evalScalar r fw v))
  | .gep elem base steps =>
      let b ← evalScalar r 64 base
      let indices ← steps.mapM fun s => evalScalar r s.ty.bits s.value
      if b == .poison || indices.contains .poison then return bind .poison
      return bind (.word (← gepOf r.mem elem (← b.concrete) r steps))
  | .load elem ptr _ =>
      let p ← evalVal r 64 ptr
      let w := typeSize elem
      let v ← r.mem.loadLE (blockOf p) (ofsOf p) w
      return bind (if r.mem.hasPoison (blockOf p) (ofsOf p) w then .poison
        else .word (maskU elem.bits v))
  | .store elem ptr value _ =>
      let p ← evalVal r 64 ptr
      let v ← evalScalar r elem.bits value
      let mem ← match v with
        | .word x => r.mem.storeLE (blockOf p) (ofsOf p) (typeSize elem) x
        | .poison => r.mem.storeLE (blockOf p) (ofsOf p) (typeSize elem) 0 true
      return { r with mem }
  | .alloca elem count bits =>
      let n ← match count with
        | some c => (evalVal r bits c).map (maskU bits)
        | none => some 1
      -- A block offset has 64 bits: a larger extent has no pointer encoding.
      guard (allocSize elem * n < 2 ^ 64)
      let (mem, b) := r.mem.alloc (allocSize elem * n)
      return { bind (.word (ptrOf b 0)) with mem }
  | .call c =>
      if let some (op, w) := scalarCall c then
        let args ← c.args.mapM (evalScalar r w)
        return bind (← op.eval w args)
      if let .fn n := c.callee then
        guard (!writesVarList n)
      if let some ptr := lifetimeMarker c then
        -- LLVM leaves the object's contents undefined at either marker.
        let p ← evalVal r 64 ptr
        return { r with mem := r.mem.forget (blockOf p) }
      if let some n := memCall c then
        guard c.ret.isNone
        return { r with mem := ← applyMem r n c.args }
      let args ← c.args.mapM (evalScalar r 64)
      -- A void call has no return word to ask for, and an unknown callee,
      -- assembly block or indirect target may write memory.
      if c.ret.isNone then
        guard (skipsVoid c.callee args)
        return r
      if args.contains .poison then
        match c.callee with
        | .fn n => if n.startsWith "llvm." then return bind .poison
        | _ => pure ()
        failure
      -- The local return oracle supplies words only. External side effects
      -- require Effect.next.
      let ws ← args.mapM Scalar.concrete
      let out ← match c.callee with
        | .fn n => r.callRet n ws
        | .asm t _ => r.asmRet t ws
        | .indirect _ => none
      return bind (.word out)
  | .freeze ty v =>
      let x ← if v == .undef then some Scalar.poison else evalScalar r ty.bits v
      return { bind (x.freeze ty.bits (r.choices r.cursor)) with cursor := r.cursor + 1 }
  | .phi ty inc =>
      let (v, _) ← inc.find? (fun x => x.2 == r.pred)
      let src := r.phiSource
      return { bind (← evalScalar src ty.bits v) with phiRegs := some src.regs }
  | .extractvalue src idx =>
      -- Checked pairs keep their fields. Any other member is arbitrary.
      match r.project src idx with
      | some x => return bind x
      | none => return r.havoc name
  | .insertvalue src insert idx =>
      -- A tracked 2-field pair keeps its fields; any other aggregate is
      -- untracked, so its word over-approximates every member.
      match r.insertPair src (← evalScalar r 64 insert) idx name with
      | some t => return t
      | none => return r.havoc name
  | .extram .. =>
      -- Unsupported operations may write memory or compute any value.
      none

/-- A `va_list` write never continues with the object's earlier bytes. -/
theorem applyInstr_varList {r : Rt} {name : Option String} {c : Call} {n : String}
    (scalar : scalarCall c = none) (callee : c.callee = .fn n)
    (writes : writesVarList n = true) : applyInstr r name (.call c) = none := by
  simp [applyInstr, scalar, callee, writes, guard, failure]

/-- A void call that is neither a lifetime marker nor a memory intrinsic
succeeds only when admitted by `skipsVoid`, and then changes nothing. -/
theorem applyInstr_voidCall {r t : Rt} {name : Option String} {c : Call}
    (scalar : scalarCall c = none) (marker : lifetimeMarker c = none)
    (memory : memCall c = none) (void : c.ret = none)
    (h : applyInstr r name (.call c) = some t) :
    t = r ∧ ∃ args, c.args.mapM (evalScalar r 64) = some args ∧
      skipsVoid c.callee args = true := by
  simp only [applyInstr, scalar] at h
  split at h <;>
  · simp only [marker, memory, void, Option.isNone_none, ite_true,
      Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    first
    | obtain ⟨_, -, args, evaluated, h⟩ := h
      cases allowed : skipsVoid c.callee args
      · simp [allowed, guard, failure] at h
      · simp [allowed, guard] at h
        exact ⟨h.symm, args, evaluated, allowed⟩
    | obtain ⟨args, evaluated, h⟩ := h
      cases allowed : skipsVoid c.callee args
      · simp [allowed, guard, failure] at h
      · simp [allowed, guard] at h
        exact ⟨h.symm, args, evaluated, allowed⟩

/-- Even if the result shadows a loop-carried operand, subsequent phis
read exactly the same predecessor state, including its poison values. -/
theorem phi_preserves_source {r t : Rt} {name ty inc}
    (h : applyInstr r name (.phi ty inc) = some t) :
    t.phiSource = r.phiSource := by
  simp only [applyInstr, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, _, _, _, rfl⟩ := h
  cases name <;> rfl

/-- Execute one basic block (its instructions then its terminator). -/
def runBlock (r : Rt) (blk : Block) : Option (Rt × Term) :=
  let r' := blk.body.foldl (fun acc s =>
    match acc with
    | none => none
    | some st => applyInstr st s.result s.body) (some r)
  match r' with
  | none => none
  | some st => some (st, blk.term)

/-- Hook fired on a `call` instruction: returns an outcome or `none`. -/
abbrev CallHook := String → List Word → Option (Option Word × Bool)

inductive Exit where
  | done (result : Scalar)
  | jump (target : String)

/-- Shared terminator logic. Poison in a selected branch condition is immediate UB. -/
def finish (r : Rt) (ret : Ty) (term : Term) : Option Exit := do
  match term with
  | .ret (some v) => return .done (← evalScalar r ret.bits v)
  | .ret none => return .done (.word 0)
  | .br t => return .jump t
  | .cbr c t e => return .jump (if (← controlWord r 1 c) != 0 then t else e)
  | .switch v d cases =>
      let w ← controlWord r 64 v
      return .jump (((cases.find? fun c => mask 64 c.value == w).map Case.target).getD d)
  -- The template chooses the destination and may have effects. Neither is
  -- modeled here, so the fallthrough label is not a sound default.
  | .callbr .. => failure
  | .unreachable => failure

/-- An unmodeled assembly branch cannot produce a successor or a result. -/
theorem finish_callbr (r : Rt) (ret : Ty) (c : Call) (t : String) (others : List String) :
    finish r ret (.callbr c t others) = none := rfl

def runFn (f : Fn) (fuel : Nat) (r : Rt) (label : String := "entry") : Option Scalar :=
  match fuel with
  | 0 => none
  | fuel' + 1 => do
      let blk ← f.blocks.find? (fun b => b.label == label)
      let (st, term) ← runBlock r blk
      match ← finish st f.ret term with
      | .done v => return v
      | .jump t => runFn f fuel' (st.arrive blk.label) t

def entryState (f : Fn) (args : List Word) (r : Rt) : Rt :=
  { r.arrive "" with args, pairs := [], regs := (f.params.zip args).map (fun ((n, _), v) => (n, .word v)) }

def runEntryValue (f : Fn) (fuel : Nat) (args : List Word) (r : Rt := { mem := Mem.empty }) :
    Option Scalar :=
  runFn f fuel (entryState f args r) "entry"

/-- Compatibility projection for concrete differential tests. -/
def runEntry (f : Fn) (fuel : Nat) (args : List Word) (r : Rt := { mem := Mem.empty }) :
    Option Word :=
  (runEntryValue f fuel args r).bind Scalar.concrete

end Klean.Llvm
