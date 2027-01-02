import Solver.Certificate.Translation

open Klean.Llvm Solver.Certificate.LinkedValue Solver.Certificate.Translation

namespace Tests.Translation
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

private def cpu (n : Nat) : X86.Cpu :=
  { rip := 4096, regs := { rdi := BitVec.ofNat 64 n, rsi := 19, rsp := 0x1008 } }

private def choose : Fn :=
  ⟨"choose", [("x", .i 32)], .i 32,
    [⟨"entry", [⟨some "zero", .icmp .eq 32 (.reg "x") (.int 32 0)⟩],
      .cbr (.reg "zero") "yes" "no"⟩,
     ⟨"no", [], .ret (some (.reg "x"))⟩,
     ⟨"yes", [], .ret (some (.int 32 7))⟩], false⟩

-- test edi,edi; je yes; mov eax,edi; ret; yes: mov eax,7; ret
private def code (cc : UInt8 := 0x74) (src : UInt8 := 0xf8) : Chunks :=
  [[0x85, 0xff], [cc, 3], [0x89, src], [0xc3], [0xb8, 7, 0, 0, 0], [0xc3]]

example : checkInput choose 4096 (code) 4 (cpu 0) = some ([2,2,5,1],7) := by decide +kernel
example : checkInput choose 4096 (code) 4 (cpu 5) = some ([2,2,2,1],5) := by decide +kernel

example {file} (bound : Installed file choose 4096 (code)) :
    ClosedForProperty file choose 4096 (code) 4 (cpu 0) [2,2,5,1] 7 :=
  closed bound (by decide +kernel)

-- Both arms would return seven here. Flipping JE to JNE still fails at the selector.
example : checkInput choose 4096 (code 0x75) 4 (cpu 7) = none := by decide +kernel
example : checkInput choose 4096 (code 0x74 0xf0) 4 (cpu 5) = none := by decide +kernel
example : checkInput choose 4096 (code) 3 (cpu 0) = none := by decide +kernel
-- A matching scalar return cannot discharge a shared store.
private def writeThenReturn : Fn :=
  ⟨"write", [("p", .ptr)], .i 32,
    [⟨"entry", [⟨none, .store (.i 32) (.reg "p") (.int 32 1) 4⟩],
      .ret (some (.int 32 0))⟩], false⟩

example : checkInput writeThenReturn 4096 [[0x31,0xc0],[0xc3]] 2 (cpu 4096) =
    none := by decide +kernel

-- The seventh integer parameter is read beyond the return address.
private def seventh : Fn :=
  ⟨"seventh", (List.range 7).map fun i => (toString i, .i 64), .i 64,
    [⟨"entry", [], .ret (some (.reg "6"))⟩], false⟩
private def stack : X86.Cpu := { cpu 0 with mem := X86.Mem.empty.writeN 0x1010 42 8 }

example : checkInput seventh 4096 [[0x48,0x8b,0x44,0x24,8],[0xc3]] 2 stack =
    some ([5,1],42) := by decide +kernel
example : checkInput seventh 4096 [[0x48,0x8b,0x44,0x24,0],[0xc3]] 2 stack =
    none := by decide +kernel

private def graph : Solver.Binary.Graph := [
  (4096, .user ⟨.bin .test .d (.reg .rdi) (.reg .rdi), 2⟩),
  (4098, .user ⟨.jcc .e 3, 2⟩),
  (4100, .user ⟨.mov .d (.reg .rax) (.reg .rdi), 2⟩),
  (4102, .user ⟨.ret, 1⟩),
  (4103, .user ⟨.mov .d (.reg .rax) (.imm 7), 5⟩),
  (4108, .user ⟨.ret, 1⟩)]

example : Solver.Binary.lift (Solver.Binary.layout 4096 (code)) = some graph := by decide +kernel

example : Symbolic.Check choose 4096 (code) 4 graph := by tv_symbolic

example {file} (link : Installed file choose 4096 (code)) :
    Symbolic.Universal file choose 4096 (code) :=
  Symbolic.sound (fuel := 4) (g := graph) link (by decide +kernel) (by tv_symbolic)

example : Symbolic.Check choose 4096 (code) 4 graph (some (1, 0)) := by tv_symbolic

-- The taken arm returns seven, exactly the excluded upper endpoint.
example : ¬ Symbolic.Check choose 4096 (code) 4 graph (some (0, 7)) := by
  intro ok
  have bad := ok (cpu 0) {mem := Mem.empty}
  have h := bad.1 (by decide +kernel)
  exact h.2.2 (by decide +kernel)

example : Solver.Binary.lift (Solver.Binary.layout 4096 (code 0x75)) ≠ some graph := by
  decide +kernel

private def identityFn : Fn :=
  ⟨"identity", [("x", .i 32)], .i 32,
    [⟨"entry", [], .ret (some (.reg "x"))⟩], false⟩

-- A different register must fail even if the arguments happen to coincide.
private def other : Solver.Binary.Graph :=
  [(4096, .user ⟨.mov .d (.reg .rax) (.reg .rsi), 2⟩), (4098, .user ⟨.ret, 1⟩)]

example : ¬ Symbolic.Check identityFn 4096 [[0x89, 0xf0], [0xc3]] 2 other := by
  intro ok
  have bad : (19 : Nat) = 5 := (ok (cpu 5) { mem := Mem.empty }).2.2.2.2
  contradiction

private def shiftMask : Fn :=
  ⟨"shiftMask", [("x", .i 32)], .i 32,
    [⟨"entry", [⟨some "s", .binop .shl {} 32 (.reg "x") (.int 32 2)⟩,
      ⟨some "r", .binop .and {} 32 (.reg "s") (.int 32 127)⟩],
      .ret (some (.reg "r"))⟩], false⟩

private def scaled : Chunks :=
  [[0x8d, 4, 0xbd, 0, 0, 0, 0], [0x83, 0xe0, 127], [0xc3]]

example {file} (link : Installed file shiftMask 4096 scaled) :
    Symbolic.Universal file shiftMask 4096 scaled :=
  Symbolic.sound (fuel := 3) (g := [
    (4096, .user ⟨.lea .d .rax { index := some .rdi, scale := .s4 }, 7⟩),
    (4103, .user ⟨.bin .and .d (.reg .rax) (.imm 127), 3⟩),
    (4106, .user ⟨.ret, 1⟩)]) link (by decide +kernel) (by tv_symbolic)

-- A byte substitution invalidates the installed range, even when both
-- sequences decode, use the same symbol, and have identical lengths.
example {file} (link : Installed file choose 4096 (code)) :
    ¬ Installed file choose 4096 (code 0x75) := by
  rintro ⟨_, img, parsed, bad⟩
  obtain ⟨_, img', parsed', good⟩ := link
  rw [parsed] at parsed'
  cases parsed'
  have mismatch : (code).flatten = (code 0x75).flatten :=
    (good (fun _ => 0)).symm.trans (bad (fun _ => 0))
  exact (by decide +kernel : (code).flatten ≠ (code 0x75).flatten) mismatch

-- The result was placed in ECX, leaving the actual ABI return register stale.
example : checkInput identityFn 4096 [[0x89, 0xf9], [0xc3]] 2 (cpu 5) = none := by
  decide +kernel

-- Same symbol and bytes, but the supplied SSA now returns a different value.
private def replaced : Fn := { identityFn with
  blocks := [⟨"entry", [], .ret (some (.int 32 6))⟩] }

example : checkInput replaced 4096 [[0x89, 0xf8], [0xc3]] 2 (cpu 5) = none := by
  decide +kernel

private def fetchWord : Fn :=
  ⟨"fetchWord", [("p", .ptr)], .i 64,
    [⟨"entry", [⟨some "r", .load (.i 64) (.reg "p") 0⟩],
      .ret (some (.reg "r"))⟩], false⟩
private def readCode : Chunks := [[72,139,7],[195]]
private def readGraph : Solver.Binary.Graph :=
  [(4096, .user ⟨.mov .q (.reg .rax) (.mem {base := some .rdi}), 3⟩), (4099, .user ⟨.ret,1⟩)]
example : Symbolic.Load.Check fetchWord 4096 readCode none readGraph := by tv_symbolic
private def one : Fn := ⟨"one", [], .i 32, [⟨"entry", [], .ret (some (.int 32 1))⟩], false⟩
private def stackCode : Chunks := [[106,1],[88],[195]]
private def stackGraph : Solver.Binary.Graph :=
  [(4096, .user ⟨.push .q (.imm 1), 2⟩), (4098, .user ⟨.pop .q (.reg .rax), 1⟩),
   (4099, .user ⟨.ret,1⟩)]
example : Symbolic.Spill.Check one 4096 stackCode 3 stackGraph (.imm 1) := by tv_symbolic

example {file} (link : Installed file fetchWord 4096 readCode) :
    Symbolic.Load.Universal file fetchWord 4096 readCode none :=
  Symbolic.Load.sound (g := readGraph) link (by rfl) (by decide +kernel) (by tv_symbolic)

example {file} (link : Installed file one 4096 stackCode) :
    Symbolic.Spill.Universal file one 4096 stackCode :=
  Symbolic.Spill.sound (fuel := 3) (g := stackGraph) (x := .imm 1) link
    (by decide +kernel) (by decide +kernel) (by tv_symbolic)

private def landing : Chunks := [243,15,30,250] :: stackCode
private def landingGraph : Solver.Binary.Graph :=
  [(4096, .user ⟨.endbr64, 4⟩), (4100, .user ⟨.push .q (.imm 1), 2⟩),
   (4102, .user ⟨.pop .q (.reg .rax), 1⟩), (4103, .user ⟨.ret, 1⟩)]

example {file} (link : Installed file one 4096 landing) :
    Symbolic.Spill.Universal file one 4096 landing :=
  Symbolic.Spill.sound (fuel := 4) (g := landingGraph) (x := .imm 1) link
    (by decide +kernel) (by decide +kernel) (by tv_symbolic)

example : Symbolic.Spill.prologue (.imm 2) 4096 landing = false := by decide +kernel
example : Symbolic.Spill.prologue (.imm 1) 4096 ([243,15,30,251] :: stackCode) = false := by
  decide +kernel

private def displaced : Solver.Binary.Graph :=
  [(4096, .user ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 8}), 4⟩),
   (4100, .user ⟨.ret,1⟩)]

private def offsetCode : Chunks := [[72,139,71,8],[195]]

example : Solver.Binary.lift (Solver.Binary.layout 4096 offsetCode) = some displaced := by
  decide +kernel

-- Even a correctly lifted graph must read the same address as the SSA load.
example : ¬ Symbolic.Load.Check fetchWord 4096 offsetCode none displaced := by
  intro ok
  let a := { cpu 32 with mem := X86.Mem.empty.writeN 32 42 8 }
  have bad := (ok a).2.2.2.2.2.2
  revert bad
  decide +kernel

private def fieldWord : Fn :=
  ⟨"fieldWord", [("p", .ptr)], .i 64,
    [⟨"entry", [⟨some "q", .gep (.i 8) (.reg "p") [⟨.i 64, .int 64 8⟩]⟩,
      ⟨some "v", .load (.i 64) (.reg "q") 8⟩], .ret (some (.reg "v"))⟩], false⟩

example {file} (link : Installed file fieldWord 4096 offsetCode) :
    Symbolic.Load.Universal file fieldWord 4096 offsetCode none :=
  Symbolic.Load.sound (g := displaced) link rfl (by decide +kernel) (by tv_symbolic)

example : ¬ Symbolic.Load.Check fieldWord 4096 readCode none readGraph := by
  intro ok
  let a := { cpu 32 with mem := X86.Mem.empty.writeN 40 42 8 }
  have bad := (ok a).2.2.2.2.2.2.2
  revert bad
  decide +kernel

-- A zero GEP tags %p; %r must share its representation to compare equal.
private def aliased : Fn :=
  ⟨"aliased", [("p", .ptr), ("r", .ptr)], .i 32,
    [⟨"entry", [⟨some "q", .gep (.i 8) (.reg "p") [⟨.i 64, .int 64 0⟩]⟩,
      ⟨some "v", .load (.i 32) (.reg "q") 4⟩,
      ⟨some "c", .icmp .eq .ptr (.reg "q") (.reg "r")⟩,
      ⟨some "z", .zext 1 32 (.reg "c")⟩], .ret (some (.reg "z"))⟩], false⟩
-- mov (%rdi),%ecx; xor %eax,%eax; cmp %rsi,%rdi; sete %al; ret
private def aliasedCode : Chunks := [[0x8b,0x0f], [0x31,0xc0], [0x48,0x39,0xf7], [0x0f,0x94,0xc0], [0xc3]]
private def aliasedGraph : Solver.Binary.Graph :=
  [(4096, .user ⟨.mov .d (.reg .rcx) (.mem {base := some .rdi}), 2⟩),
   (4098, .user ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   (4100, .user ⟨.bin .cmp .q (.reg .rdi) (.reg .rsi), 3⟩),
   (4103, .user ⟨.setcc .e (.reg .rax), 3⟩), (4106, .user ⟨.ret, 1⟩)]
private def unequalCode : Chunks := [[0x8b,0x0f], [0x31,0xc0], [0xc3]]
private def unequalGraph : Solver.Binary.Graph :=
  [(4096, .user ⟨.mov .d (.reg .rcx) (.mem {base := some .rdi}), 2⟩),
   (4098, .user ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩), (4100, .user ⟨.ret, 1⟩)]

example {file} (link : Installed file aliased 4096 aliasedCode) :
    Symbolic.Load.Universal file aliased 4096 aliasedCode none :=
  Symbolic.Load.sound (g := aliasedGraph) link (by rfl) (by decide +kernel) (by tv_symbolic)

example : Solver.Binary.lift (Solver.Binary.layout 4096 unequalCode) = some unequalGraph := by
  decide +kernel

-- Equal argument addresses make an always-false result wrong.
example : ¬ Symbolic.Load.Check aliased 4096 unequalCode none unequalGraph := by
  intro ok
  let a := { cpu 32 with regs := { rdi := 32, rsi := 32, rsp := 0x1008 } }
  have bad := (ok a).2.2.2.2.2.2.2.2.2.2.2.2
  revert bad
  decide +kernel

-- A null test cannot share the tagged representation, so it has no entry state.
private def nullTest : Fn :=
  { aliased with blocks := [⟨"entry",
      [⟨some "q", .gep (.i 8) (.reg "p") [⟨.i 64, .int 64 0⟩]⟩,
       ⟨some "c", .icmp .eq .ptr (.reg "q") .null⟩,
       ⟨some "z", .zext 1 32 (.reg "c")⟩], .ret (some (.reg "z"))⟩] }
example : Symbolic.Load.comparable nullTest = false := by decide +kernel
example (g) : ¬ Symbolic.Load.Check nullTest 4096 unequalCode none g := fun ok => ok (cpu 0)

private def negative : Fn :=
  ⟨"negative", [("x", .i 32)], .i 1,
    [⟨"entry", [⟨some "c", .icmp .slt 32 (.reg "x") (.int 32 3)⟩],
      .ret (some (.reg "c"))⟩], false⟩

private def less (cc : X86.Cc) : Solver.Binary.Graph :=
  [(4096, .user ⟨.bin .cmp .d (.reg .rdi) (.imm 3), 3⟩),
   (4099, .user ⟨.setcc cc (.reg .rax), 3⟩), (4102, .user ⟨.ret, 1⟩)]

private def compareCode (op : UInt8) : Chunks := [[131,255,3],[15,op,192],[195]]

example : Solver.Binary.lift (Solver.Binary.layout 4096 (compareCode 156)) = some (less .l) := by
  decide +kernel
example : Symbolic.Check negative 4096 (compareCode 156) 3 (less .l) := by tv_symbolic
example : Solver.Binary.lift (Solver.Binary.layout 4096 (compareCode 157)) ≠ some (less .l) := by
  decide +kernel
example : ¬ Symbolic.Check negative 4096 (compareCode 157) 3 (less .ge) := by
  intro ok
  have bad := (ok (cpu 0) {mem := Mem.empty}).2.2.2.2.2.2.2
  revert bad
  decide +kernel

open Solver.Core Solver.EndToEnd.Simulation

example {w n v guardAt s u} (proof : Transferred w n v guardAt s u)
    (P : Nat → Prop)
    (ssa : ContractSatisfied (silent SSA.source) u
      (observed SSA.result (fun _ => True) (fun r => ∀ x, r = some x → P x)
        (fun _ _ => True) (fun _ => True))) :
    ∀ t, Reachable machine s t → ∀ x, output w t = some x → P x :=
  (transfer_return_contract (w := w) (guardAt := guardAt) proof.1
    (pre := fun _ => True) (post := fun r => ∀ x, r = some x → P x)
    (guarantee := fun _ _ => True) (safe := fun _ => True) (fun _ => trivial) ssa).reachPost

example {w n v guardAt s u} (proof : Transferred w n v guardAt s u)
    {tr t} (path : Steps machine s tr t) : same s t ∧ tr.length ≤ n :=
  ⟨transfer_readonly proof ⟨_, path⟩, (transfer_step_bound proof).1 _ _ path⟩

open Symbolic.Modular

private def setter : Fn :=
  ⟨"setter", [("p", .ptr), ("x", .i 64)], .void,
    [⟨"entry", [⟨some "q", .gep (.i 8) (.reg "p") [⟨.i 64, .int 64 8⟩]⟩,
      ⟨none, .store (.i 64) (.reg "q") (.reg "x") 8⟩], .ret none⟩], false⟩

private def storeCode : Chunks := [[72,137,119,8],[195]]
private def storeGraph (sz : X86.Size := .q) (off : X86.Val := 8) (reg : X86.GPR := .rsi) :
    Solver.Binary.Graph :=
  [(4096, .user ⟨.mov sz (.mem {base := some .rdi, disp := off}) (.reg reg), 4⟩),
   (4100, .user ⟨.ret, 1⟩)]

example {file} (link : Installed file setter 4096 storeCode) :
    Universal file setter 4096 storeCode none :=
  sound (g := storeGraph) link rfl (by decide +kernel) (by tv_symbolic)

example : ¬ Check setter 4096 storeCode none (storeGraph .q 16) := by
  intro h
  have bad : (40 : Nat) = 48 := (h (cpu 32) (cpu 0)).2.2.2.2.2.2.2.1.1
  contradiction

example : ¬ Check setter 4096 storeCode none (storeGraph .d) := by
  intro h
  have bad : (8 : Nat) = 4 := (h (cpu 32) (cpu 0)).2.2.2.2.2.2.2.1.2.1
  contradiction

example : ¬ Check setter 4096 storeCode none (storeGraph .q 8 .rdi) := by
  intro h
  have bad : (19 : Nat) = 32 := (h (cpu 32) (cpu 0)).2.2.2.2.2.2.2.1.2.2
  contradiction

private def callee : Target := ⟨"helper", 4104, 1, 1, 2, [32], true, false, false⟩
private def wrapper (ret : Val := .reg "r") : Fn :=
  ⟨"wrapper", [("x", .i 32)], .i 32, [⟨"entry",
    [⟨some "r", .call { callee := .fn "helper", args := [.reg "x"], ret := some (.i 32) }⟩],
    .ret (some ret)⟩], false⟩

private def callCode : Chunks := [[232,3,0,0,0],[195]]
private def callGraph : Solver.Binary.Graph :=
  [(4096, .user ⟨.call (.rel 3), 5⟩), (4101, .user ⟨.ret, 1⟩)]

example {file} (link : Installed file wrapper 4096 callCode)
    (binding : Symbolic.Modular.linked file (some callee) = true) :
    Universal file wrapper 4096 callCode (some callee) :=
  sound (g := callGraph) link binding (by decide +kernel) (by tv_symbolic)

example : ¬ Check wrapper 4096 callCode (some { callee with pc := 4105 }) callGraph := by
  intro h
  have bad : (4104 : Nat) = 4105 := (h (cpu 0) (cpu 0)).2.2.2.2.1
  contradiction

example : ¬ Check (wrapper (.int 32 1)) 4096 callCode (some callee) callGraph := by
  intro h
  have bad : (0 : Nat) = 1 := (h (cpu 0) (cpu 0)).2.2.2.2.2.2.2.2.2
  contradiction

-- A null test after a zero GEP must not reach a modular receipt either.
private def nullCall (rhs : Val) : Fn :=
  ⟨"nullCall", [("p", .ptr)], .i 32, [⟨"entry",
    [⟨some "q", .gep (.i 8) (.reg "p") [⟨.i 64, .int 64 0⟩]⟩,
     ⟨none, .call { callee := .fn "helper", args := [], ret := some (.i 32) }⟩,
     ⟨some "c", .icmp .eq .ptr (.reg "q") rhs⟩,
     ⟨some "z", .zext 1 32 (.reg "c")⟩], .ret (some (.reg "z"))⟩], false⟩
private def nullTarget := some { callee with widths := [] }

-- call helper; xor eax,eax; ret answers zero even when %p is null.
private def zeroCode : Chunks := [[232,3,0,0,0],[49,192],[195]]
private def zeroGraph : Solver.Binary.Graph :=
  [(4096, .user ⟨.call (.rel 3), 5⟩), (4101, .user ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩),
   (4103, .user ⟨.ret, 1⟩)]
-- call helper; mov eax,1; ret
private def oneCode : Chunks := [[232,6,0,0,0],[184,1,0,0,0],[195]]
private def oneGraph : Solver.Binary.Graph :=
  [(4096, .user ⟨.call (.rel 6), 5⟩), (4101, .user ⟨.mov .d (.reg .rax) (.imm 1), 5⟩),
   (4106, .user ⟨.ret, 1⟩)]
private def oneTarget := some { callee with pc := 4107, widths := [] }

example : Solver.Binary.lift (Solver.Binary.layout 4096 zeroCode) = some zeroGraph := by
  decide +kernel
example : Solver.Binary.lift (Solver.Binary.layout 4096 oneCode) = some oneGraph := by
  decide +kernel

example : Symbolic.Load.comparable (nullCall .null) = false := by decide +kernel
example (d g) : ¬ Check (nullCall .null) 4096 zeroCode d g := fun h => h (cpu 0) (cpu 0)

-- Both operands share the external block, so the same call keeps its receipt.
example {file} (link : Installed file (nullCall (.reg "p")) 4096 oneCode)
    (binding : Symbolic.Modular.linked file oneTarget = true) :
    Universal file (nullCall (.reg "p")) 4096 oneCode oneTarget :=
  sound (g := oneGraph) link binding (by decide +kernel) (by tv_symbolic)

private def savedCode : Chunks := [[83],[232,2,0,0,0],[91],[195]]
private def savedGraph : Solver.Binary.Graph :=
  [(4096, .user ⟨.push .q (.reg .rbx), 1⟩), (4097, .user ⟨.call (.rel 2), 5⟩),
   (4102, .user ⟨.pop .q (.reg .rbx), 1⟩), (4103, .user ⟨.ret, 1⟩)]

example : Solver.Binary.lift (Solver.Binary.layout 4096 savedCode) = some savedGraph := by
  decide +kernel
example : Check wrapper 4096 savedCode (some { callee with spill := true }) savedGraph := by
  tv_symbolic
example : ¬ Check wrapper 4096 savedCode (some callee) savedGraph := by
  intro h
  have bad : false = true := (h (cpu 0) (cpu 0)).2.2.2.2.2.2.1
  contradiction

private def forwardLoad : Fn :=
  ⟨"forwardLoad", [("p", .ptr)], .i 32, [⟨"entry",
    [⟨some "v", .load (.i 32) (.reg "p") 0⟩,
     ⟨some "r", .call {callee := .fn "helper", args := [.reg "v"], ret := some (.i 32)}⟩],
    .ret (some (.reg "r"))⟩], false⟩

private def forwardCode : Chunks := [[139,127,4],[235,3]]
private def forwardGraph (off : X86.Val) : Solver.Binary.Graph :=
  [(4096, .user ⟨.mov .d (.reg .rdi) (.mem {base := some .rdi, disp := off}), 3⟩),
   (4099, .user ⟨.jmp (.rel 3), 2⟩)]
private def forwardTarget := some { callee with direct := false }

example : Solver.Binary.lift (Solver.Binary.layout 4096 forwardCode) = some (forwardGraph 4) := by
  decide +kernel
example : Check forwardLoad 4096 [[139,127,0],[235,3]] forwardTarget (forwardGraph 0) := by
  tv_symbolic

example : ¬ Check forwardLoad 4096 forwardCode forwardTarget (forwardGraph 4) := by
  intro h
  let a := { cpu 32 with mem := X86.Mem.empty.writeN 32 42 4 }
  have bad := (h a (cpu 0)).2.2.2.2.2.2.2.2.2.2.1.2.1
  revert bad
  decide +kernel

private def optionalCall : Fn :=
  ⟨"optionalCall", [("x", .i 32)], .void,
    [⟨"entry", [⟨some "b", .icmp .eq 32 (.reg "x") (.int 32 0)⟩], .cbr (.reg "b") "end" "go"⟩,
     ⟨"go", [⟨none, .call {callee := .fn "helper", args := [.reg "x"], ret := some (.i 32)}⟩],
       .br "end"⟩, ⟨"end", [], .ret none⟩], false⟩

private def guardCode : Chunks := [[133,255],[116,2],[235,2],[195]]
private def guardGraph (cc : X86.Cc) : Solver.Binary.Graph :=
  [(4096, .user ⟨.bin .test .d (.reg .rdi) (.reg .rdi), 2⟩),
   (4098, .user ⟨.jcc cc 2, 2⟩), (4100, .user ⟨.jmp (.rel 2), 2⟩),
   (4102, .user ⟨.ret, 1⟩)]
private def tailTarget := some { callee with direct := false, optional := true }

example : Solver.Binary.lift (Solver.Binary.layout 4096 guardCode) = some (guardGraph .e) := by
  decide +kernel
example : Check optionalCall 4096 guardCode tailTarget (guardGraph .e) := by tv_symbolic

example : ¬ Check optionalCall 4096 guardCode tailTarget (guardGraph .ne) := by
  intro h
  have taken := (h (cpu 1) (cpu 0)).2.2.1 (by decide +kernel)
  exact taken.2.2.2.2 (by decide +kernel) |>.2

end Tests.Translation
