import X86.Semantics

/-! Exact-slice long-mode decoder. A proposed instruction boundary is useful only
if the entire slice parses. No implicit zero padding or ignored suffixes. -/
namespace Solver.Binary
open X86

inductive Insn where
  | user (i : Instr)
  | trap
  deriving Repr, DecidableEq

def Insn.length : Insn → Nat
  | .user i => i.len
  | .trap => 2

namespace Decode

private def reg (n : Nat) : GPR := GPR.ofIndex ⟨n % 16, by omega⟩

private def operand (rex n : Nat) (sz : Size) : Operand :=
  if rex == 0 && sz == .b && n ≥ 4 then .reg (reg (n - 4)) true else .reg (reg n)

/-- Consume exactly n bytes for an immediate or displacement. -/
private def field (n : Nat) (xs : List Nat) (signed := true) : Option Val := do
  guard (xs.length == n)
  let v := xs.foldr (fun b acc => b + 256 * acc) 0
  let z := BitVec.ofNat (8 * n) v
  return if signed then z.signExtend 64 else z.setWidth 64

structure Args where
  digit : Nat
  r : Nat
  rm : Operand
  rest : List Nat

private def modRM (seg : Option Seg) (rex : Nat) (sz : Size) (xs : List Nat) : Option Args := do
  let m :: xs := xs | none
  let md := m / 64
  let digit := m / 8 % 8
  let r := digit + rex / 4 % 2 * 8
  let b := rex % 2 * 8
  let x := rex / 2 % 2 * 8
  let rm := m % 8
  if md == 3 then return ⟨digit, r, operand rex (rm + b) sz, xs⟩
  let (base, idx, scale, tail) ←
    if rm == 4 then do
      let sib :: tail := xs | none
      let i := sib / 8 % 8 + x
      let scale := match sib / 64 with
        | 0 => Scale.s1 | 1 => .s2 | 2 => .s4 | _ => .s8
      pure (sib % 8, if i == 4 then none else some (reg i), scale, tail)
    else pure (rm, none, Scale.s1, xs)
  let noBase := md == 0 && base == 5
  let n := if md == 1 then 1 else if md == 2 || noBase then 4 else 0
  let d ← field n (tail.take n)
  let ea : Ea := if noBase && rm != 4 then {ripRel := true, disp := d, seg := seg}
    else {base := if noBase then none else some (reg (base + b)), index := idx,
          scale := scale, disp := d, seg := seg}
  return ⟨digit, r, .mem ea, tail.drop n⟩

-- The legacy SIMD map reuses exactly the scalar addressing rules. A register
-- in r/m selects the XMM file unless the opcode explicitly names a GPR.
private def xmm (n : Nat) : Option XmmReg := XmmReg.all[n]?

private def vector (xs : List Nat) : Option Op := do
  let h :: tail := xs | none
  let p := if [0x66, 0xf2, 0xf3].contains h then h else 0
  let h :: tail := (if p == 0 then xs else tail) | none
  let rex := if h / 16 == 4 then h else 0
  let 0x0f :: op :: rest := (if rex == 0 then h :: tail else tail) | none
  let a ← modRM none rex .d rest
  guard a.rest.isEmpty
  let r ← xmm a.r
  let source (rr : XmmReg → Op) (mem : Ea → Op) : Option Op := do
    match a.rm with
    | .reg b false => return rr (← xmm b.index.val)
    | .mem ea => return mem ea
    | _ => none
  let wide := rex ≥ 0x48
  let scalar := p == 0xf2 || p == 0xf3
  let dbl := p == 0xf2 || p == 0x66
  let sz := if dbl then Size.q else Size.d
  if p == 0x66 && (op == 0x6e || op == 0x7e) then
    let z := if wide then Size.q else Size.d
    let load := op == 0x6e
    match a.rm with
    | .reg b false => return .vmovg load z r b
    | .mem ea => return if load then .vmovgld z r ea else .vmovgst z ea r
    | _ => none
  if p == 0xf3 && op == 0x7e then return ← source (.vmovq r) (.vmovgld .q r)
  if p == 0x66 && op == 0xd6 then
    return ← source (fun b => .vmovq b r) (fun ea => .vmovgst .q ea r)
  if op == 0x6f || op == 0x7f || op == 0x28 || op == 0x29 || op == 0x10 || op == 0x11 then
    let load := op == 0x6f || op == 0x28 || op == 0x10
    if scalar && (op == 0x10 || op == 0x11) then
      return ← source (fun b => if load then .vmovs sz r b else .vmovs sz b r)
        (fun ea => if load then .vmovsld sz r ea else .vmovsst sz ea r)
    let k ← match op with
      | 0x6f | 0x7f => if p == 0x66 then some VMovKind.dqa else if p == 0xf3 then some .dqu else none
      | _ => if scalar then none else if op == 0x28 || op == 0x29 then
               some (if dbl then .apd else .aps) else some (if dbl then .upd else .ups)
    return ← source (fun b => if load then .vmov k r b else .vmov k b r)
      (fun ea => if load then .vload k r ea else .vstore k ea r)
  if let some k := (match op with
      | 0x58 => some VArithOp.add | 0x59 => some .mul
      | 0x5c => some .sub | 0x5e => some .div | _ => none) then
    if scalar then return ← source (.varith k sz r) (.varithm k sz r)
    return ← source (.vparith k dbl r) (.vparithm k dbl r)
  if scalar then
    match op with
    | 0x51 => source (.vsqrt sz r) (.vsqrtm sz r)
    | 0x5a => if dbl then source (.vcvtsd2ss r) (.vcvtsd2ssm r)
              else source (.vcvtss2sd r) (.vcvtss2sdm r)
    | 0x5d | 0x5f => source (.vminmax (op == 0x5f) sz r) (.vminmaxm (op == 0x5f) sz r)
    | 0x2a =>
      match a.rm with
      | .reg b false => return .vcvtsi2 dbl wide r b
      | .mem ea => return .vcvtsi2m dbl wide r ea
      | _ => none
    | 0x2c => source (.vcvtt2si dbl wide (reg a.r)) (.vcvtt2sim dbl wide (reg a.r))
    | 0x2d => source (.vcvt2si dbl wide (reg a.r)) (.vcvt2sim dbl wide (reg a.r))
    | _ => none
  else
    if op == 0x2e || op == 0x2f then
      return ← source (.vcomis (op == 0x2f) sz r) (.vcomism (op == 0x2f) sz r)
    let k ← match op with
      | 0x54 => some (if dbl then VBinKind.andpd else .andps)
      | 0x55 => some (if dbl then .andnpd else .andnps)
      | 0x56 => some (if dbl then .orpd else .orps)
      | 0x57 => some (if dbl then .xorpd else .xorps)
      | 0xdb => if dbl then some .and else none
      | 0xdf => if dbl then some .andn else none
      | 0xeb => if dbl then some .or else none
      | 0xef => if dbl then some .xor else none
      | _ => none
    source (.vbin k r) (.vbinm k r)

private def condition (n : Nat) : Cc :=
  match n % 16 with
  | 0 => .o | 1 => .no | 2 => .b | 3 => .ae | 4 => .e | 5 => .ne | 6 => .be | 7 => .a
  | 8 => .s | 9 => .ns | 10 => .p | 11 => .np | 12 => .l | 13 => .ge | 14 => .le | _ => .g

private def binary (digit : Nat) : Option BinKind :=
  match digit with
  | 0 => some .add | 1 => some .or | 2 => some .adc | 3 => some .sbb
  | 4 => some .and | 5 => some .sub
  | 6 => some .xor | 7 => some .cmp | _ => none

private def scalar (seg : Option Seg) (rex opcode : Nat) (sz : Size) (xs : List Nat) : Option Op := do
  let b := rex % 2 * 8
  if 0xb0 ≤ opcode && opcode ≤ 0xbf then
    let width := if opcode < 0xb8 then Size.b else sz
    return .mov width (operand rex (opcode % 8 + b) width) (.imm (← field width.bytes xs false))
  if 0x50 ≤ opcode && opcode ≤ 0x5f then
    guard xs.isEmpty
    let width := if sz == .w then Size.w else .q
    let o := Operand.reg (reg (opcode % 8 + b))
    return if opcode < 0x58 then .push width o else .pop width o
  if opcode == 0x68 || opcode == 0x6a then
    guard (sz != .w)
    return .push .q (.imm (← field (if opcode == 0x6a then 1 else 4) xs))
  if opcode == 0x0f then
    let op :: ys := xs | none
    if 0xc8 ≤ op && op ≤ 0xcf then
      guard (ys.isEmpty && sz != .w)
      return .bswap sz (reg (op % 8 + b))
    let set := 0x90 ≤ op && op ≤ 0x9f
    let src := if set || op == 0xb6 || op == 0xbe then Size.b
               else if op == 0xb7 || op == 0xbf then .w else sz
    let a ← modRM seg rex src ys
    if op == 0xba then
      let kind ← [BitKind.bt, .bts, .btr, .btc][a.digit - 4]?
      guard (a.digit ≥ 4 && !a.rm.isMem)
      return .bit kind sz a.rm (.imm (← field 1 a.rest false))
    guard a.rest.isEmpty
    if set then return .setcc (condition op) a.rm
    if 0x40 ≤ op && op ≤ 0x4f then return .cmov (condition op) sz (reg a.r) a.rm
    match op with
    | 0xb6 | 0xb7 | 0xbe | 0xbf =>
      guard (src.bytes < sz.bytes)
      return .movx (if op < 0xbe then .zero else .sign) sz src (reg a.r) a.rm
    | 0xb1 => return .cmpxchg sz a.rm (reg a.r)
    | 0xc1 =>
      -- XADD writes the register before the memory operand in step.
      -- Exclude address dependencies on that register.
      let .mem ea := a.rm | none
      guard (ea.base != some (reg a.r) && ea.index != some (reg a.r))
      return .xadd sz a.rm (reg a.r)
    | 0xa3 => return .bit .bt sz a.rm (.reg (reg a.r))
    | 0xab | 0xb3 | 0xbb =>
      guard (!a.rm.isMem)
      let k := if op == 0xab then BitKind.bts else if op == 0xb3 then .btr else .btc
      return .bit k sz a.rm (.reg (reg a.r))
    | 0xbc | 0xbd =>
      guard (sz != .w)
      return .bitcnt (if op == 0xbd then .bsr else .bsf) sz (reg a.r) a.rm
    | 0xaf => return .imulr sz (reg a.r) a.rm none
    | 0x1f => guard (a.digit == 0); return .nop (some a.rm)
    | _ => none
  let arith := opcode < 0x40
  let byte := (arith && opcode % 2 == 0) ||
    [0x80, 0x88, 0x8a, 0x84, 0xc0, 0xc6, 0xd0, 0xd2, 0xf6, 0xfe].contains opcode
  let width := if byte then Size.b else sz
  if arith && (opcode % 8 == 4 || opcode % 8 == 5) then
    return .bin (← binary (opcode / 8)) width (.reg .rax) (.imm (← field (min width.bytes 4) xs))
  if opcode == 0xa8 || opcode == 0xa9 then
    let z := if opcode == 0xa8 then Size.b else sz
    return .bin .test z (.reg .rax) (.imm (← field (min z.bytes 4) xs (z != .b)))
  let a ← modRM seg rex width xs
  let r := operand rex a.r width
  let n := min width.bytes 4
  match opcode with
  | 0x69 | 0x6b =>
    let imm ← field (if opcode == 0x6b then 1 else n) a.rest
    return .imulr width (reg a.r) a.rm (some imm)
  | 0xc6 | 0xc7 => guard (a.digit == 0); return .mov width a.rm (.imm (← field n a.rest))
  | 0x80 | 0x81 | 0x83 =>
    return .bin (← binary a.digit) width a.rm (.imm (← field (if opcode == 0x83 then 1 else n) a.rest))
  | 0xf6 | 0xf7 =>
    if a.digit == 0 then return .bin .test width a.rm (.imm (← field n a.rest))
    guard (a.rest.isEmpty && (a.digit == 2 || a.digit == 3))
    return .un (if a.digit == 2 then .not else .neg) width a.rm
  | 0xc0 | 0xc1 | 0xd0 | 0xd1 | 0xd2 | 0xd3 =>
    let amount ← if opcode == 0xc0 || opcode == 0xc1 then do
        let [k] := a.rest | none
        pure (ShiftAmt.imm8 (BitVec.ofNat 8 k))
      else do
        guard a.rest.isEmpty
        pure (if opcode == 0xd0 || opcode == 0xd1 then .imm8 1 else .cl)
    if a.digit < 2 then
      return .rot (if a.digit == 0 then .rol else .ror) width a.rm amount
    let kind ← match a.digit with
      | 4 => some ShiftKind.shl | 5 => some .shr | 7 => some .sar | _ => none
    return .shift kind width a.rm amount
  | _ =>
    guard a.rest.isEmpty
    match opcode with
    | 0x63 =>
      guard (sz == .q)
      return .movx .sign .q .d (reg a.r) a.rm
    | 0x87 => return .xchg width a.rm r
    | 0x88 | 0x89 => return .mov width a.rm r
    | 0x8a | 0x8b => return .mov width r a.rm
    | 0x8d =>
      let .mem ea := a.rm | none
      return .lea width (reg a.r) ea
    | 0x84 | 0x85 => return .bin .test width a.rm r
    | 0x8f =>
      guard (a.digit == 0)
      return .pop (if sz == .w then .w else .q) a.rm
    | 0xfe =>
      guard (a.digit < 2)
      return .un (if a.digit == 0 then .inc else .dec) width a.rm
    | 0xff =>
      match a.digit with
      | 0 => return .un .inc width a.rm
      | 1 => return .un .dec width a.rm
      | 2 => guard (sz != .w); return .call (.indirect a.rm)
      | 4 => guard (sz != .w); return .jmp (.indirect a.rm)
      | 6 => return .push (if sz == .w then .w else .q) a.rm
      | _ => none
    | _ =>
      guard (arith && opcode % 8 < 4)
      let k ← binary (opcode / 8)
      return if opcode % 8 < 2 then .bin k width a.rm r else .bin k width r a.rm

private def parse (xs : List Nat) : Option Op := do
  match xs with
  | 0xf0 :: rest =>
    -- Preserve the prefix on the decoded memory destination. Reuse
    -- scalar's width, addressing and exact immediate-length checks.
    let h :: tail := rest | none
    let rex := if h / 16 == 4 then h else 0
    let op :: args := (if rex == 0 then rest else tail) | none
    let sz := if rex ≥ 0x48 then Size.q else .d
    let locked ← match ← scalar none rex op sz args with
      | .bin k z (.mem ea) src => pure (Op.bin k z (.mem { ea with lock := true }) src)
      | .un k z (.mem ea) => pure (.un k z (.mem { ea with lock := true }))
      | .cmpxchg z (.mem ea) r => pure (.cmpxchg z (.mem { ea with lock := true }) r)
      | .xadd z (.mem ea) r => pure (.xadd z (.mem { ea with lock := true }) r)
      | _ => none
    guard locked.lockable
    return locked
  | [0xf3, 0x0f, 0x1e, 0xfa] => return .endbr64
  | [0x98] => return .cext .cwde
  | [0x48, 0x98] => return .cext .cdqe
  | [0x99] => return .cext .cdq
  | [0x48, 0x99] => return .cext .cqo
  | [0xf4] => return .hlt
  | [0xc3] => return .ret
  | [0xc9] => return .leave
  | [0xf5] => return .flagop .cmc
  | [0xf8] => return .flagop .clc
  | [0xf9] => return .flagop .stc
  | [0xfc] => return .flagop .cld
  | [0xfd] => return .flagop .std
  | [0x90] | [0x66, 0x90] => return .nop none
  -- Only the exact byte comparison; other prefixes and widths stay undecoded.
  | [0xf3, 0xa6] => return .repstrop .repe .cmps .b
  | 0xe9 :: ys => return .jmp (.rel (← field 4 ys))
  | 0xeb :: ys => return .jmp (.rel (← field 1 ys))
  | 0xe8 :: ys => return .call (.rel (← field 4 ys))
  | _ => pure ()
  -- Alignment padding may repeat the operand-size prefix before a CS override.
  let padding := xs.dropWhile (· == 0x66)
  let body := if padding.head? == some 0x2e then padding.drop 1 else padding
  if let 0x0f :: 0x1f :: tail := body then
    let a ← modRM none 0 .d tail
    guard (a.digit == 0 && a.rest.isEmpty)
    return .nop (some a.rm)
  let o :: ys := xs | none
  if 0x70 ≤ o && o ≤ 0x7f then return .jcc (condition o) (← field 1 ys)
  if o == 0x0f then
    let k :: tail := ys | none
    if 0x80 ≤ k && k ≤ 0x8f then return .jcc (condition k) (← field 4 tail)
  -- The counter branches take a rel8 only; the `67` address-size prefix
  -- selects ECX over RCX for both JECXZ and the LOOP counter.
  let addr32 := o == 0x67
  let e :: tail := if addr32 then ys else xs | none
  if e == 0xe3 then return .jcxz addr32 (← field 1 tail)
  if e == 0xe0 then return .loop .loopne addr32 (← field 1 tail)
  if e == 0xe1 then return .loop .loope addr32 (← field 1 tail)
  if e == 0xe2 then return .loop .loop addr32 (← field 1 tail)
  -- The legacy operand-size and repeat prefixes can occur in either order.
  let wordFirst := o == 0x66 && ys.head? == some 0xf3
  let rep := o == 0xf3 || wordFirst
  let seg := if o == 0x64 then some Seg.fs else if o == 0x65 then some .gs else none
  let xs := if rep || seg.isSome then ys else xs
  let word := wordFirst || xs.head? == some 0x66
  let h :: tail := (if word then xs.drop 1 else xs) | none
  let rex := if 0x40 ≤ h && h ≤ 0x4f then h else 0
  let op :: args := (if rex == 0 then h :: tail else tail) | none
  let sz := if rex ≥ 0x48 then Size.q else if word then .w else .d
  if [0xa4, 0xa5, 0xaa, 0xab].contains op then
    guard (args.isEmpty && seg.isNone)
    let k := if op < 0xaa then StringOp.movs else .stos
    let width := if op % 2 == 0 then Size.b else sz
    return if rep then .repstrop .rep k width else .strop k width
  if rep && op == 0x0f then
    -- `F3` selects the bit counts in the two-byte map.
    let k :: tail := args | none
    let kind ← if k == 0xb8 then some BitCntKind.popcnt else if k == 0xbc then some .tzcnt
      else if k == 0xbd then some .lzcnt else none
    guard (!(word && rex ≥ 0x48))
    let a ← modRM seg rex sz tail
    guard a.rest.isEmpty
    return .bitcnt kind sz (reg a.r) a.rm
  guard (!rep && !(word && rex ≥ 0x48))
  scalar seg rex op sz args

end Decode

def decode (bytes : List UInt8) : Option Insn := do
  guard (bytes.length ≤ 15)
  if bytes == [0x0f, 0x05] then return .trap
  let xs := bytes.map UInt8.toNat
  return .user ⟨← Decode.parse xs <|> Decode.vector xs, bytes.length⟩

/-- A property may restrict the instruction set. Its classification must
reconstruct the exact instruction, including the proposed length. -/
def decodeAs {α : Type} (classify : Op → Option α) (op : α → Op)
    (bs : List UInt8) : Option α := do
  let some (.user ins) := decode bs | none
  let a ← classify ins.op
  if ins = ⟨op a, bs.length⟩ ∧ (op a).lockIllegal = false then some a else none

theorem decodeAs_exact {α : Type} {classify : Op → Option α} {op : α → Op}
    {bs : List UInt8} {a : α} (ok : decodeAs classify op bs = some a) :
    decode bs = some (.user ⟨op a, bs.length⟩) ∧ (op a).lockIllegal = false := by
  unfold decodeAs at ok
  split at ok <;> try contradiction
  next ins hit =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ok
    obtain ⟨b, _, h⟩ := ok
    split at h <;> try contradiction
    next good =>
      cases h
      exact ⟨by rw [hit, good.1], good.2⟩

end Solver.Binary
