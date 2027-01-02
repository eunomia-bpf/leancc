import Solver.Llvm.Semantics

/-!
Separation laws for private byte memory. A store determines the bytes inside
its range and leaves every other byte of every allocation unchanged. A new
allocation is unreadable and distinct from all earlier ones. The laws hold for
every offset, width and stored value, so array indices and trip counts may stay
symbolic. Shared memory and device accesses are outside this model.
-/
namespace Klean.Llvm

/-- Byte tables agree in length and every block number has been issued. -/
def Mem.Wf (m : Mem) : Prop :=
  ∀ x ∈ m.blocks, x.2.init.length = x.2.bytes.length ∧
    x.2.poison.length = x.2.bytes.length ∧ x.1 < m.next

def Mem.size (m : Mem) (b : Nat) : Nat := (m.bytesOf b).length

/-- The deferred-failure mark of one byte. -/
def Mem.marked (m : Mem) (b i : Nat) : Bool :=
  match m.block? b with
  | none => false
  | some blk => blk.poison[i]? == some true

/-- The byte that a little-endian store places at relative position `i`. -/
def byteOf (v i : Nat) : UInt8 := UInt8.ofNat ((v / 2 ^ (8 * i)) % 256)

/-- Two byte ranges that cannot share a byte. -/
def Apart (b ofs n b' ofs' k : Nat) : Prop := b ≠ b' ∨ ofs + n ≤ ofs' ∨ ofs' + k ≤ ofs

theorem Mem.empty_wf : Mem.empty.Wf := fun _ h => nomatch h

theorem Mem.block?_wf {m : Mem} (wf : m.Wf) {b blk} (h : m.block? b = some blk) :
    blk.init.length = blk.bytes.length ∧ blk.poison.length = blk.bytes.length ∧ b < m.next := by
  obtain ⟨x, found, rfl⟩ := Option.map_eq_some_iff.mp h
  have key := List.find?_some found
  simp only [beq_iff_eq] at key
  exact key ▸ wf x (List.mem_of_find?_eq_some found)

/-- A block that holds any byte was issued before the allocation counter. -/
theorem Mem.lt_next {m : Mem} (wf : m.Wf) {b} (live : 0 < m.size b) : b < m.next := by
  unfold Mem.size Mem.bytesOf at live
  split at live
  · simp at live
  · exact (Mem.block?_wf wf ‹_›).2.2

/-! ### Single bytes -/

private theorem Mem.block?_replace {m : Mem} {b blk} (found : m.block? b = some blk)
    (new : Data) (c : Nat) :
    Mem.block? { m with blocks := m.blocks.map (fun x => if x.1 == b then (b, new) else x) } c =
      if c = b then some new else m.block? c := by
  have keys : ((fun x : Nat × Data => x.1 == c) ∘ fun x => if x.1 == b then (b, new) else x) =
      fun x => x.1 == c := by
    funext x
    by_cases hx : x.1 = b <;> simp [hx]
  simp only [Mem.block?, List.find?_map, keys, Option.map_map]
  cases hf : m.blocks.find? (fun x => x.1 == c) with
  | none =>
    have : c ≠ b := by
      rintro rfl
      simp [Mem.block?, hf] at found
    simp [this]
  | some x =>
    have key := List.find?_some hf
    simp only [beq_iff_eq] at key
    by_cases hc : c = b <;> simp [key, hc]

theorem Mem.writeByte_spec {m m' : Mem} {b ofs v p} (wf : m.Wf)
    (h : m.writeByte b ofs v p = some m') :
    m'.Wf ∧ m'.next = m.next ∧ (∀ c, m'.size c = m.size c) ∧
    (∀ c j, m'.readByte c j = if c = b ∧ j = ofs then some v else m.readByte c j) ∧
    (∀ c j, m'.marked c j = if c = b ∧ j = ofs then p else m.marked c j) := by
  unfold Mem.writeByte at h
  split at h
  · contradiction
  rename_i blk found
  split at h
  · contradiction
  rename_i old inside
  simp only [Option.some.injEq] at h
  subst h
  obtain ⟨initLen, poisonLen, issued⟩ := Mem.block?_wf wf found
  have bound : ofs < blk.bytes.length := (List.getElem?_eq_some_iff.mp inside).1
  have lookup := Mem.block?_replace found
    ⟨blk.bytes.set ofs v, blk.init.set ofs true, blk.poison.set ofs p⟩
  refine ⟨?_, rfl, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, mem, rfl⟩ := List.mem_map.mp hx
    split
    · exact ⟨by simp [initLen], by simp [poisonLen], issued⟩
    · exact wf y mem
  · intro c
    simp only [Mem.size, Mem.bytesOf, lookup]
    by_cases hc : c = b
    · subst hc; simp [found]
    · simp [hc]
  · intro c j
    simp only [Mem.readByte, lookup]
    by_cases hc : c = b
    · subst hc
      by_cases hj : j = ofs
      · subst hj; simp [initLen, bound]
      · simp [found, hj, Ne.symm hj]
    · simp [hc]
  · intro c j
    simp only [Mem.marked, lookup]
    by_cases hc : c = b
    · subst hc
      by_cases hj : j = ofs
      · subst hj; simp [poisonLen, bound]
      · simp [found, hj, Ne.symm hj]
    · simp [hc]

theorem Mem.writeByte_some {m : Mem} {b ofs v p} (inside : ofs < m.size b) :
    ∃ m', m.writeByte b ofs v p = some m' := by
  unfold Mem.size Mem.bytesOf at inside
  unfold Mem.writeByte
  cases found : m.block? b with
  | none => simp [found] at inside
  | some blk =>
    simp only [found] at inside
    simp [List.getElem?_eq_getElem inside]

/-! ### Multi-byte stores -/

private theorem Mem.store_go {b ofs w v : Nat} {p : Bool} (fuel i : Nat) {acc m' : Mem}
    (wf : acc.Wf) (le : i ≤ w) (enough : w - i ≤ fuel)
    (h : Mem.storeLE.go b ofs w v p fuel i acc = some m') :
    m'.Wf ∧ m'.next = acc.next ∧ (∀ c, m'.size c = acc.size c) ∧
    (∀ c j, m'.readByte c j = if c = b ∧ ofs + i ≤ j ∧ j < ofs + w
      then some (byteOf v (j - ofs)) else acc.readByte c j) ∧
    (∀ c j, m'.marked c j = if c = b ∧ ofs + i ≤ j ∧ j < ofs + w
      then p else acc.marked c j) := by
  have stop : i = w → acc = m' → _ := fun (hi : i = w) (ha : acc = m') =>
    show m'.Wf ∧ m'.next = acc.next ∧ (∀ c, m'.size c = acc.size c) ∧
      (∀ c j, m'.readByte c j = if c = b ∧ ofs + i ≤ j ∧ j < ofs + w
        then some (byteOf v (j - ofs)) else acc.readByte c j) ∧
      (∀ c j, m'.marked c j = if c = b ∧ ofs + i ≤ j ∧ j < ofs + w
        then p else acc.marked c j) by
      subst ha
      have none : ∀ c j, ¬(c = b ∧ ofs + i ≤ j ∧ j < ofs + w) := by omega
      exact ⟨wf, rfl, fun _ => rfl, fun c j => (ite_eq_right (none c j)).symm,
        fun c j => (ite_eq_right (none c j)).symm⟩
  induction fuel generalizing i acc with
  | zero =>
    have hi : i = w := by omega
    simp only [Mem.storeLE.go, ite_eq_left hi, Option.some.injEq] at h
    exact stop hi h
  | succ fuel ih =>
    by_cases hi : i = w
    · simp only [Mem.storeLE.go, ite_eq_left hi, Option.some.injEq] at h
      exact stop hi h
    simp only [Mem.storeLE.go, ite_eq_right hi] at h
    split at h
    · contradiction
    rename_i next write
    obtain ⟨wf1, next1, size1, read1, mark1⟩ := Mem.writeByte_spec wf write
    have tail := ih (i + 1) wf1 (by omega) (by omega) h (fun hi' ha => by
      subst ha
      have none : ∀ c j, ¬(c = b ∧ ofs + (i + 1) ≤ j ∧ j < ofs + w) := by omega
      exact ⟨wf1, rfl, fun _ => rfl, fun c j => (ite_eq_right (none c j)).symm,
        fun c j => (ite_eq_right (none c j)).symm⟩)
    obtain ⟨wf2, next2, size2, read2, mark2⟩ := tail
    refine ⟨wf2, next2.trans next1, fun c => (size2 c).trans (size1 c), fun c j => ?_, fun c j => ?_⟩
    · rw [read2, read1]
      by_cases here : c = b ∧ j = ofs + i
      · obtain ⟨rfl, rfl⟩ := here
        rw [ite_eq_right (by omega), ite_eq_left ⟨rfl, rfl⟩, ite_eq_left ⟨rfl, by omega, by omega⟩]
        simp [byteOf]
      · rw [ite_eq_right here]
        exact ite_congr (propext (by omega)) (fun _ => rfl) (fun _ => rfl)
    · rw [mark2, mark1]
      by_cases here : c = b ∧ j = ofs + i
      · obtain ⟨rfl, rfl⟩ := here
        rw [ite_eq_right (by omega), ite_eq_left ⟨rfl, rfl⟩, ite_eq_left ⟨rfl, by omega, by omega⟩]
      · rw [ite_eq_right here]
        exact ite_congr (propext (by omega)) (fun _ => rfl) (fun _ => rfl)

/-- The complete effect of one store on allocations, bytes and marks. -/
theorem Mem.storeLE_spec {m m' : Mem} {b ofs w v : Nat} {p : Bool} (wf : m.Wf)
    (h : m.storeLE b ofs w v p = some m') :
    m'.Wf ∧ m'.next = m.next ∧ (∀ c, m'.size c = m.size c) ∧
    (∀ c j, m'.readByte c j = if c = b ∧ ofs ≤ j ∧ j < ofs + w
      then some (byteOf v (j - ofs)) else m.readByte c j) ∧
    (∀ c j, m'.marked c j = if c = b ∧ ofs ≤ j ∧ j < ofs + w then p else m.marked c j) :=
  Mem.store_go (w + 1) 0 wf (Nat.zero_le _) (by omega) h

private theorem Mem.store_go_some {b ofs w v : Nat} {p : Bool} (fuel i : Nat) {acc : Mem}
    (wf : acc.Wf) (le : i ≤ w) (enough : w - i ≤ fuel)
    (inside : ∀ k, i ≤ k → k < w → ofs + k < acc.size b) :
    ∃ m', Mem.storeLE.go b ofs w v p fuel i acc = some m' := by
  induction fuel generalizing i acc with
  | zero =>
    have hi : i = w := by omega
    exact ⟨acc, by simp [Mem.storeLE.go, hi]⟩
  | succ fuel ih =>
    by_cases hi : i = w
    · exact ⟨acc, by simp [Mem.storeLE.go, hi]⟩
    obtain ⟨next, write⟩ := Mem.writeByte_some (v := byteOf v i) (p := p)
      (inside i (Nat.le_refl _) (by omega))
    obtain ⟨wf1, -, size1, -, -⟩ := Mem.writeByte_spec wf write
    obtain ⟨m', tail⟩ := ih (i + 1) wf1 (by omega) (by omega)
      (fun k hk lt => size1 b ▸ inside k (by omega) lt)
    refine ⟨m', ?_⟩
    unfold byteOf at write
    simp only [Mem.storeLE.go, ite_eq_right hi, write, tail]

/-- A store within the allocation cannot fail. -/
theorem Mem.storeLE_some {m : Mem} {b ofs w v : Nat} {p : Bool} (wf : m.Wf)
    (inside : ofs + w ≤ m.size b) : ∃ m', m.storeLE b ofs w v p = some m' :=
  Mem.store_go_some (w + 1) 0 wf (Nat.zero_le _) (by omega) (fun k _ _ => by omega)

/-! ### Loads -/

private def assemble (f : Nat → Option UInt8) (i : Nat) : Nat → Nat → Option Nat
  | 0, acc => some acc
  | n + 1, acc => (f i).bind fun x => assemble f (i + 1) n (acc + x.toNat * 2 ^ (8 * i))

private theorem Mem.load_go (m : Mem) (b ofs w fuel i acc : Nat) (le : i ≤ w)
    (enough : w - i ≤ fuel) :
    Mem.loadLE.go m b ofs w fuel i acc =
      assemble (fun k => m.readByte b (ofs + k)) i (w - i) acc := by
  induction fuel generalizing i acc with
  | zero =>
    have hi : i = w := by omega
    simp [Mem.loadLE.go, hi, assemble]
  | succ fuel ih =>
    by_cases hi : i = w
    · simp [Mem.loadLE.go, hi, assemble]
    rw [show w - i = (w - (i + 1)) + 1 by omega]
    simp only [Mem.loadLE.go, ite_eq_right hi, assemble]
    cases m.readByte b (ofs + i) with
    | none => rfl
    | some x => exact ih (i + 1) _ (by omega) (by omega)

private theorem Mem.load_eq (m : Mem) (b ofs w : Nat) :
    m.loadLE b ofs w = assemble (fun k => m.readByte b (ofs + k)) 0 w 0 :=
  Mem.load_go m b ofs w (w + 1) 0 0 (Nat.zero_le _) (by omega)

private theorem assemble_congr {f g : Nat → Option UInt8} (n i acc : Nat)
    (same : ∀ k, i ≤ k → k < i + n → f k = g k) : assemble f i n acc = assemble g i n acc := by
  induction n generalizing i acc with
  | zero => rfl
  | succ n ih =>
    simp only [assemble, same i (Nat.le_refl _) (by omega)]
    congr 1
    funext x
    exact ih (i + 1) _ (fun k hk lt => same k (by omega) (by omega))

/-- A load depends only on the bytes in its own range. -/
theorem Mem.loadLE_congr {m m' : Mem} {b ofs b' ofs' w : Nat}
    (same : ∀ k, k < w → m.readByte b (ofs + k) = m'.readByte b' (ofs' + k)) :
    m.loadLE b ofs w = m'.loadLE b' ofs' w := by
  rw [Mem.load_eq, Mem.load_eq]
  exact assemble_congr w 0 0 (fun k _ lt => same k (by omega))

private theorem assemble_bytes (v n i : Nat) :
    assemble (fun k => some (byteOf v k)) i n (v % 2 ^ (8 * i)) = some (v % 2 ^ (8 * (i + n))) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have step : v % 2 ^ (8 * i) + (byteOf v i).toNat * 2 ^ (8 * i) = v % 2 ^ (8 * (i + 1)) := by
      rw [show 8 * (i + 1) = 8 * i + 8 by omega, Nat.pow_add, Nat.mod_mul, Nat.mul_comm (2 ^ (8 * i))]
      simp [byteOf]
    simp only [assemble, Option.bind_some, step]
    rw [ih (i + 1), show i + 1 + n = i + (n + 1) by omega]

/-- Reading back a store returns the stored value at the access width. -/
theorem Mem.loadLE_storeLE_same {m m' : Mem} {b ofs w v : Nat} {p : Bool} (wf : m.Wf)
    (h : m.storeLE b ofs w v p = some m') : m'.loadLE b ofs w = some (v % 2 ^ (8 * w)) := by
  have read := (Mem.storeLE_spec wf h).2.2.2.1
  have bytes : assemble (fun k => m'.readByte b (ofs + k)) 0 w 0 =
      assemble (fun k => some (byteOf v k)) 0 w 0 :=
    assemble_congr w 0 0 (fun k _ lt => by
      rw [read, ite_eq_left ⟨rfl, by omega, by omega⟩, Nat.add_sub_cancel_left])
  have whole := assemble_bytes v w 0
  simp only [Nat.mul_zero, Nat.pow_zero, Nat.mod_one, Nat.zero_add] at whole
  rw [Mem.load_eq, bytes, whole]

/-- A store leaves loads from separate ranges unchanged, including failed ones. -/
theorem Mem.loadLE_storeLE_apart {m m' : Mem} {b ofs n b' ofs' k v : Nat} {p : Bool} (wf : m.Wf)
    (apart : Apart b ofs n b' ofs' k) (h : m.storeLE b ofs n v p = some m') :
    m'.loadLE b' ofs' k = m.loadLE b' ofs' k := by
  refine Mem.loadLE_congr (fun j lt => ?_)
  rw [(Mem.storeLE_spec wf h).2.2.2.1, ite_eq_right]
  unfold Apart at apart
  rintro ⟨rfl, lo, hi⟩
  omega

/-! ### Deferred-failure marks -/

theorem Mem.hasPoison_iff (m : Mem) (b ofs w : Nat) :
    m.hasPoison b ofs w = true ↔ ∃ k, k < w ∧ m.marked b (ofs + k) = true := by
  unfold Mem.hasPoison Mem.marked
  cases m.block? b with
  | none => simp
  | some blk =>
    simp only [List.any_eq_true, id_eq, beq_iff_eq, exists_eq_right, List.mem_iff_getElem?,
      List.getElem?_take, List.getElem?_drop]
    constructor
    · rintro ⟨k, h⟩
      split at h
      · exact ⟨k, ‹_›, h⟩
      · contradiction
    · rintro ⟨k, lt, h⟩
      exact ⟨k, by simp [lt, h]⟩

theorem Mem.hasPoison_storeLE_same {m m' : Mem} {b ofs w v : Nat} {p : Bool} (wf : m.Wf)
    (width : 0 < w) (h : m.storeLE b ofs w v p = some m') : m'.hasPoison b ofs w = p := by
  have mark := (Mem.storeLE_spec wf h).2.2.2.2
  have inside : ∀ k, k < w → m'.marked b (ofs + k) = p := fun k lt => by
    rw [mark, ite_eq_left ⟨rfl, by omega, by omega⟩]
  apply Bool.eq_iff_iff.mpr
  rw [Mem.hasPoison_iff]
  constructor
  · rintro ⟨k, lt, set⟩
    exact inside k lt ▸ set
  · exact fun hp => ⟨0, width, (inside 0 width).trans hp⟩

theorem Mem.hasPoison_storeLE_apart {m m' : Mem} {b ofs n b' ofs' k v : Nat} {p : Bool} (wf : m.Wf)
    (apart : Apart b ofs n b' ofs' k) (h : m.storeLE b ofs n v p = some m') :
    m'.hasPoison b' ofs' k = m.hasPoison b' ofs' k := by
  have same : ∀ j, j < k → m'.marked b' (ofs' + j) = m.marked b' (ofs' + j) := fun j lt => by
    rw [(Mem.storeLE_spec wf h).2.2.2.2, ite_eq_right]
    unfold Apart at apart
    rintro ⟨rfl, lo, hi⟩
    omega
  apply Bool.eq_iff_iff.mpr
  rw [Mem.hasPoison_iff, Mem.hasPoison_iff]
  exact exists_congr fun j => and_congr_right fun lt => by rw [same j lt]

/-! ### Fresh allocations -/

theorem Mem.alloc_block (m : Mem) (n c : Nat) :
    (m.alloc n).1.block? c = if c = m.next then
      some ⟨List.replicate n 0, List.replicate n false, List.replicate n false⟩
    else m.block? c := by
  by_cases h : c = m.next
  · simp [Mem.alloc, Mem.block?, h]
  · simp [Mem.alloc, Mem.block?, h, Ne.symm h]

theorem Mem.alloc_wf {m : Mem} (wf : m.Wf) (n : Nat) : (m.alloc n).1.Wf := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | old
  · simp [Mem.alloc]
  · obtain ⟨a, b, c⟩ := wf x old
    exact ⟨a, b, Nat.lt_succ_of_lt c⟩

theorem Mem.alloc_size (m : Mem) (n c : Nat) :
    (m.alloc n).1.size c = if c = m.next then n else m.size c := by
  by_cases h : c = m.next <;> simp [Mem.size, Mem.bytesOf, Mem.alloc_block, h]

/-- A new block is unreadable before its first store. -/
theorem Mem.alloc_readByte (m : Mem) (n c j : Nat) :
    (m.alloc n).1.readByte c j = if c = m.next then none else m.readByte c j := by
  by_cases h : c = m.next <;> simp [Mem.readByte, Mem.alloc_block, h, List.getElem?_replicate]

theorem Mem.alloc_marked (m : Mem) (n c j : Nat) :
    (m.alloc n).1.marked c j = if c = m.next then false else m.marked c j := by
  by_cases h : c = m.next <;> simp [Mem.marked, Mem.alloc_block, h, List.getElem?_replicate]

/-- Allocation preserves every load from an earlier block. -/
theorem Mem.loadLE_alloc {m : Mem} {n b ofs w : Nat} (old : b ≠ m.next) :
    (m.alloc n).1.loadLE b ofs w = m.loadLE b ofs w :=
  Mem.loadLE_congr (fun k _ => by rw [Mem.alloc_readByte, ite_eq_right old])

/-! ### Instructions -/

theorem blockOf_ptrOf (b ofs : Nat) (h : ofs < 2 ^ 64) : blockOf (ptrOf b ofs) = b := by
  unfold blockOf ptrOf
  omega

theorem ofsOf_ptrOf (b ofs : Nat) (h : ofs < 2 ^ 64) : ofsOf (ptrOf b ofs) = ofs := by
  unfold ofsOf ptrOf
  omega

theorem Mem.forget_wf {m : Mem} (wf : m.Wf) (b : Nat) : (m.forget b).Wf := by
  intro x hx
  obtain ⟨y, old, rfl⟩ := List.mem_map.mp hx
  obtain ⟨init, poison, below⟩ := wf y old
  split
  · exact ⟨by simpa using init, by simpa using poison, below⟩
  · exact ⟨init, poison, below⟩

/-- An instruction other than a store or allocation leaves memory as it was,
or forgets the contents of one block. -/
private def Keeps (m : Mem) (o : Option Rt) : Prop :=
  ∀ t, o = some t → t.mem = m ∨ ∃ b, t.mem = m.forget b

private theorem keeps_none {m} : Keeps m none := fun _ h => nomatch h

private theorem keeps_some {m} {u : Rt} (h : u.mem = m ∨ ∃ b, u.mem = m.forget b) :
    Keeps m (some u) :=
  fun _ e => Option.some.inj e ▸ h

private theorem keeps_bind {α m} {o : Option α} {f : α → Option Rt} (h : ∀ a, Keeps m (f a)) :
    Keeps m (o.bind f) := fun t e => by
  obtain ⟨a, -, e⟩ := Option.bind_eq_some_iff.mp e
  exact h a t e

theorem Mem.splice_wf {m m' : Mem} {b ofs cells} (wf : m.Wf)
    (run : m.splice b ofs cells = some m') : m'.Wf ∧ m'.next = m.next := by
  obtain ⟨next, ⟨d, found⟩, tables⟩ := Mem.splice_tables run
  have issued := (Mem.block?_wf wf found).2.2
  refine ⟨fun x member => ?_, next⟩
  rw [next]
  rcases tables x member with old | ⟨key, initLen, poisonLen⟩
  · exact wf x old
  · exact ⟨initLen, poisonLen, key ▸ issued⟩

theorem Mem.fill_wf {m m' : Mem} {b ofs n cell} (wf : m.Wf)
    (run : m.fill b ofs n cell = some m') : m'.Wf ∧ m'.next = m.next := by
  simp only [Mem.fill, Option.bind_eq_bind, Option.bind_eq_some_iff] at run
  obtain ⟨_, -, _, -, run⟩ := run
  exact Mem.splice_wf wf run

theorem Mem.copy_wf {m m' : Mem} {db dofs sb sofs n} (wf : m.Wf)
    (run : m.copy db dofs sb sofs n = some m') : m'.Wf ∧ m'.next = m.next := by
  simp only [Mem.copy, Option.bind_eq_bind, Option.bind_eq_some_iff] at run
  obtain ⟨_, -, _, -, _, -, run⟩ := run
  exact Mem.splice_wf wf run

theorem applyMem_wf {r : Rt} {name args mem} (wf : r.mem.Wf)
    (run : applyMem r name args = some mem) : mem.Wf ∧ mem.next = r.mem.next := by
  have same : some r.mem = some mem → mem.Wf ∧ mem.next = r.mem.next :=
    fun h => Option.some.inj h ▸ ⟨wf, rfl⟩
  simp only [applyMem, Option.bind_eq_bind, Option.bind_eq_some_iff] at run
  obtain ⟨⟨op, w, _⟩, -, run⟩ := run
  split at run
  case h_2 => contradiction
  simp only [Option.bind_eq_some_iff] at run
  obtain ⟨d, -, n, -, _, -, run⟩ := run
  cases op <;> dsimp only at run <;> simp only [Option.bind_eq_some_iff] at run
  case set =>
    obtain ⟨v, -, run⟩ := run
    split at run
    · exact same run
    · exact Mem.fill_wf wf run
  all_goals
    obtain ⟨s, -, run⟩ := run
    split at run
    · exact same run
    · simp only [Option.bind_eq_some_iff] at run
      obtain ⟨_, -, run⟩ := run
      exact Mem.copy_wf wf run

/-- No memory intrinsic is also a lifetime marker. -/
private theorem lifetimeMarker_of_memCall {c : Call} {n} (h : memCall c = some n) :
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

/-- Every instruction keeps memory well formed and never reissues a block. -/
theorem applyInstr_wf {r t : Rt} {name i} (wf : r.mem.Wf) (h : applyInstr r name i = some t) :
    t.mem.Wf ∧ r.mem.next ≤ t.mem.next := by
  have keep : Keeps r.mem (applyInstr r name i) → t.mem.Wf ∧ r.mem.next ≤ t.mem.next :=
    fun k => by
      rcases k t h with same | ⟨b, same⟩
      · rw [same]; exact ⟨wf, Nat.le_refl _⟩
      · rw [same]; exact ⟨Mem.forget_wf wf b, Nat.le_refl _⟩
  have bound : ∀ (u : Rt) (x : Scalar), (u.bindResult name x).mem = u.mem := by
    intro u x; cases name <;> rfl
  cases i with
  | store elem ptr value align =>
    simp only [applyInstr, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨p, -, x, -, h⟩ := h
    cases x <;> simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    all_goals
      obtain ⟨mem, write, rfl⟩ := h
      have spec := Mem.storeLE_spec wf write
      exact ⟨spec.1, Nat.le_of_eq spec.2.1.symm⟩
  | alloca elem count =>
    cases count <;> simp only [applyInstr, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    all_goals
      obtain ⟨n, -, rfl⟩ := h
      exact ⟨Mem.alloc_wf wf _, Nat.le_succ _⟩
  | call c =>
    cases intrinsic : memCall c with
    | some n =>
      simp only [applyInstr, intrinsic, lifetimeMarker_of_memCall intrinsic] at h
      split at h
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at h
        obtain ⟨_, -, _, -, rfl⟩ := h
        rw [bound]
        exact ⟨wf, Nat.le_refl _⟩
      · cases callee : c.callee with
        | fn m =>
          simp only [callee, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
            Option.some.injEq] at h
          obtain ⟨_, -, _, -, mem, write, rfl⟩ := h
          have spec := applyMem_wf wf write
          exact ⟨spec.1, Nat.le_of_eq spec.2.symm⟩
        | asm text args => simp [memCall, callee] at intrinsic
        | indirect target => simp [memCall, callee] at intrinsic
    | none =>
      apply keep
      simp only [applyInstr, intrinsic, Option.bind_eq_bind, Option.pure_def]
      repeat' first
        | refine keeps_bind fun _ => ?_
        | refine keeps_some ?_
        | exact keeps_none
        | split
      all_goals first
        | exact Or.inl rfl
        | exact Or.inr ⟨_, rfl⟩
        | exact Or.inl (bound _ _)
  | insertvalue src insert idx =>
    apply keep
    intro u hu
    simp only [applyInstr, Option.bind_eq_bind] at hu
    obtain ⟨x, hx, ht⟩ := Option.bind_eq_some_iff.mp hu
    cases found : r.insertPair src x idx name with
    | some u' =>
      rw [found] at ht
      obtain ⟨rfl⟩ := Option.some.inj ht
      exact Or.inl (Rt.insertPair_mem found)
    | none =>
      rw [found] at ht
      obtain ⟨rfl⟩ := Option.some.inj ht
      exact Or.inl (by simp only [Rt.havoc]; exact bound _ _)
  | _ =>
    apply keep
    simp only [applyInstr, Option.bind_eq_bind, Option.pure_def]
    repeat' first
      | refine keeps_bind fun _ => ?_
      | refine keeps_some ?_
      | exact keeps_none
      | split
    all_goals first
      | exact Or.inl rfl
      | exact Or.inr ⟨_, rfl⟩
      | exact Or.inl (bound _ _)

/-- A block body preserves the same invariant, whatever its length. -/
theorem runBlock_wf {r t : Rt} {blk term} (wf : r.mem.Wf) (h : runBlock r blk = some (t, term)) :
    t.mem.Wf ∧ r.mem.next ≤ t.mem.next := by
  have body : ∀ (code : List Stmt) (acc : Option Rt) (u : Rt),
      (∀ s, acc = some s → s.mem.Wf ∧ r.mem.next ≤ s.mem.next) →
      code.foldl (fun acc s => match acc with
        | none => none
        | some st => applyInstr st s.result s.body) acc = some u →
      u.mem.Wf ∧ r.mem.next ≤ u.mem.next := by
    intro code
    induction code with
    | nil => exact fun acc u ok h => ok u h
    | cons st rest ih =>
      intro acc u ok h
      refine ih _ u (fun s step => ?_) h
      cases acc with
      | none => contradiction
      | some a =>
        obtain ⟨good, le⟩ := ok a rfl
        obtain ⟨good', le'⟩ := applyInstr_wf good step
        exact ⟨good', Nat.le_trans le le'⟩
  unfold runBlock at h
  dsimp only at h
  split at h
  · contradiction
  rename_i u run
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, -⟩ := h
  exact body blk.body (some r) u (fun s e => Option.some.inj e ▸ ⟨wf, Nat.le_refl _⟩) run

/-- A successful store changes only memory, through one byte-range write. -/
theorem store_writes {r t : Rt} {name elem ptr value align p}
    (addr : evalVal r 64 ptr = some p)
    (store : applyInstr r name (.store elem ptr value align) = some t) :
    ∃ v q mem, r.mem.storeLE (blockOf p) (ofsOf p) (typeSize elem) v q = some mem ∧
      t = { r with mem } := by
  simp only [applyInstr, addr, Option.bind_eq_bind, Option.bind_some,
    Option.bind_eq_some_iff] at store
  obtain ⟨x, -, h⟩ := store
  cases x <;> simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  all_goals
    obtain ⟨mem, write, rfl⟩ := h
    exact ⟨_, _, mem, write, rfl⟩

/-- Reading through the written pointer returns the value at the type width. -/
theorem load_after_store {r t : Rt} {name name' elem ptr ptr' value align align' p x}
    (wf : r.mem.Wf) (fits : elem.bits ≤ 8 * typeSize elem)
    (addr : evalVal r 64 ptr = some p) (data : evalScalar r elem.bits value = some (.word x))
    (same : evalVal t 64 ptr' = some p)
    (store : applyInstr r name (.store elem ptr value align) = some t) :
    applyInstr t name' (.load elem ptr' align') =
      some (t.bindResult name' (.word (maskU elem.bits x))) := by
  simp only [applyInstr, addr, data, Option.bind_eq_bind, Option.bind_some,
    Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at store
  obtain ⟨mem, write, rfl⟩ := store
  have loaded := Mem.loadLE_storeLE_same wf write
  have clean : mem.hasPoison (blockOf p) (ofsOf p) (typeSize elem) = false := by
    by_cases width : 0 < typeSize elem
    · exact Mem.hasPoison_storeLE_same wf width write
    · apply Bool.eq_false_iff.mpr
      rw [Ne, Mem.hasPoison_iff]
      omega
  have mask : maskU elem.bits (x % 2 ^ (8 * typeSize elem)) = maskU elem.bits x :=
    Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow 2 fits)
  simp [applyInstr, same, loaded, clean, mask]

/-- A stored deferred failure is observed by the next overlapping load. -/
theorem load_after_poison {r t : Rt} {name name' elem ptr ptr' value align align' p}
    (wf : r.mem.Wf) (width : 0 < typeSize elem)
    (addr : evalVal r 64 ptr = some p) (data : evalScalar r elem.bits value = some .poison)
    (same : evalVal t 64 ptr' = some p)
    (store : applyInstr r name (.store elem ptr value align) = some t) :
    applyInstr t name' (.load elem ptr' align') = some (t.bindResult name' .poison) := by
  simp only [applyInstr, addr, data, Option.bind_eq_bind, Option.bind_some,
    Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at store
  obtain ⟨mem, write, rfl⟩ := store
  simp [applyInstr, same, Mem.loadLE_storeLE_same wf write,
    Mem.hasPoison_storeLE_same wf width write]

/-- A separate load observes the same scalar before and after a store. -/
theorem load_across_store {r t : Rt} {name name' elem elem' ptr ptr' value align align' p q}
    (wf : r.mem.Wf) (addr : evalVal r 64 ptr = some p) (other : evalVal r 64 ptr' = some q)
    (apart : Apart (blockOf p) (ofsOf p) (typeSize elem) (blockOf q) (ofsOf q) (typeSize elem'))
    (store : applyInstr r name (.store elem ptr value align) = some t) :
    applyInstr t name' (.load elem' ptr' align') =
      (applyInstr r name' (.load elem' ptr' align')).map fun u => { u with mem := t.mem } := by
  obtain ⟨v, m, mem, write, rfl⟩ := store_writes addr store
  have other' : evalVal { r with mem } 64 ptr' = some q := by
    rw [← other]
    cases ptr' <;> rfl
  simp only [applyInstr, other, other', Option.bind_eq_bind, Option.bind_some,
    Mem.loadLE_storeLE_apart wf apart write, Mem.hasPoison_storeLE_apart wf apart write]
  cases r.mem.loadLE (blockOf q) (ofsOf q) (typeSize elem') with
  | none => rfl
  | some loaded => cases name' <;> rfl

end Klean.Llvm
