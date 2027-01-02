import Solver.CallGraph.LinkedDispatch

/-! Three immutable slots, two distinct implementations. Use the linked entry
addresses as graph keys so the symbolic call and the physical load can share
one ordered table. The linked execution covers the landing instruction only. -/
namespace IndirectArray
open Solver.Core Solver.CallGraph Klean.Llvm
open Solver.Binary.Artifact Solver.Machine.Image
open Solver.EndToEnd.LinkedBlock Solver.EndToEnd.LinkedPointer

-- Nonzero upper halves exercise the full width of the pointer loads.
private def leftPC : Nat := 0x100001000
private def rightPC : Nat := leftPC + 4

private def table : Table := ⟨[leftPC, rightPC, leftPC], [], [leftPC, rightPC]⟩

private def graph : Graph := .fork leftPC
  (.leaf 0 ⟨0, 1, 0, [], [.known 0 table], []⟩)
  (.fork rightPC (.leaf leftPC ⟨1, 0, 0, [], [], []⟩) (.leaf rightPC ⟨2, 0, 0, [], [], []⟩))

private def handler (name : String) : Fn :=
  { name, params := [], ret := .void, blocks := [⟨"entry", [], .ret none⟩] }

private def call : Call := { callee := .indirect (.reg "fp"), args := [], ret := none }

private def entryBlock : Klean.Llvm.Block := ⟨"entry", [⟨none, .call call⟩], .ret none⟩

private def caller : Fn :=
  { name := "dispatch", params := [("fp", .ptr)], ret := .void,
    blocks := [entryBlock] }

private def program (slots : List Nat) : ReadOnly.Image := .fork leftPC
  (.leaf 0 ⟨0, caller, [("%fp", slots)]⟩)
  (.fork rightPC (.leaf leftPC ⟨1, handler "left", []⟩) (.leaf rightPC ⟨2, handler "right", []⟩))

private theorem programVerified : ReadOnly.Verified (program table.initial) :=
  ReadOnly.verified (g := graph) (by decide +kernel) (by decide +kernel) (by decide +kernel)

-- Dropping a destination fails coverage. Deduplicating the ordered import
-- keeps both destinations but loses a valid selector.
example : ({ table with targets := [leftPC] }).check = false := by decide +kernel
example : ReadOnly.checkPart graph (program table.targets) (program table.targets) = false := by
  decide +kernel

-- ELF64 ET_EXEC with two RX landing instructions and a separate read-only array.
private def segment (flags off base size : Nat) : Nat :=
  1 + (flags <<< 32) + (off <<< 64) + (base <<< 128) + (base <<< 192) +
    (size <<< 256) + (size <<< 320) + (1 <<< 384)

private def file : File :=
  let elf := 0x00010102464c457f + (2 <<< 128) + (62 <<< 144) + (1 <<< 160) +
    (leftPC <<< 192) + (64 <<< 256) + (64 <<< 416) + (56 <<< 432) + (2 <<< 448)
  let entries := 0x100001000 + (0x100001004 <<< 64) + (0x100001000 <<< 128)
  ⟨208, .leaf (elf + (segment 5 176 leftPC 8 <<< (8 * 64)) +
    (segment 4 184 0x100002000 24 <<< (8 * 120)) +
    (0xfa1e0ff3fa1e0ff3 <<< (8 * 176)) + (entries <<< (8 * 184)))⟩

private def linked : List LinkedSlot :=
  [⟨184, leftPC, leftPC⟩, ⟨192, rightPC, rightPC⟩, ⟨200, leftPC, leftPC⟩]

example (i : Nat) (s : LinkedSlot) (h : linked[i]? = some s) :
    file.field s.offset 8 = some s.pc ∧ table.initial[i]? = some s.implementation ∧
      s.implementation ∈ table.targets :=
  Table.boundSlot (read := fun o => file.field o 8) (by decide +kernel) (by decide +kernel) i s h

-- Neither an absent binding nor an empty slot list certifies dispatch.
example : table.matches linked (fun o => if o == 192 then none else file.field o 8) = false := by
  decide +kernel
example : Table.matches ⟨[], [], []⟩ [] (fun _ => none) = false := by decide +kernel

-- Valid targets in the wrong positions do not bind a linked column.
example : table.matches linked (fun o => file.field (o + 8) 8) = false := by decide +kernel
example : table.matches [⟨192, rightPC, rightPC⟩, ⟨184, leftPC, leftPC⟩, ⟨200, leftPC, leftPC⟩]
    (fun o => file.field o 8) = false := by decide +kernel

private def text : Mapping := ⟨176, 8, leftPC, 8, false⟩
private def data : Mapping := ⟨184, 24, 0x100002000, 24, false⟩
private def img : Image := ⟨leftPC, [text.segment file, data.segment file false]⟩

private theorem parsed : parse file.bytes false = some img := by
  unfold img
  apply File.parsed (off := 64) (stride := 56) (count := 2)
  · decide +kernel
  · simp only [headers, header, File.le_eq, File.length] <;> rfl
  · simp only [Solver.Machine.Image.check, List.all_cons, List.all_nil, text, data,
      Mapping.segment, File.segment_size]
    decide +kernel

private def slot (k : Nat) := data.base + 8 * k
private def row (k pc : Nat) : Solver.EndToEnd.LinkedPointer.Row := ⟨slot k, pc, [], 0, 0⟩

private def rows := table.initial.mapIdx row

private theorem receipts : ∀ r ∈ rows, Receipt file img r :=
  batch (data := data) (text := text) (exec := false)
    parsed (by decide +kernel) (.tail _ (.head _)) (by decide +kernel) (.head _)
    (by decide +kernel)

private theorem receipt {k pc : Nat} (hit : table.initial[k]? = some pc) :
    Receipt file img (row k pc) := by
  apply receipts
  unfold rows
  apply List.mem_of_getElem? (i := k)
  rw [List.getElem?_mapIdx, hit]
  rfl

-- Slot 1 cannot select the other valid handler. Slot 3 is past the array.
example : inspect file data text (row 1 leftPC) = false := by decide +kernel
example : inspect file data text (row 3 leftPC) = false := by decide +kernel

-- Permuting imports preserves the target set. Swapping the two physical
-- slots for the repeated destination even preserves the sequence of PCs.
example : LinkedDispatch.matchesImport (program [rightPC, leftPC, leftPC]) 0 call
    slot rows = false := by decide +kernel
example : LinkedDispatch.matchesImport (program table.initial) 0 call
    slot rows.reverse = false := by decide +kernel

example : LinkedDispatch.matchesImport (program []) 0 call slot [] = false := by decide +kernel
example : LinkedDispatch.matchesImport (program table.initial) 0 { call with args := [.null] }
    slot rows = false := by decide +kernel
example : LinkedDispatch.matchesImport (program table.initial) 0 { call with ret := some (.i 32) }
    slot rows = false := by decide +kernel

private def read {p : Platform} (s : State p) (k : Nat) : Nat :=
  (pointer (slot k)).load s.memory 0

-- Whichever slot starts execution, the landing step preserves the whole
-- array. A fresh in-bounds selection at any reachable cut stays in the graph.
example {p : Platform} (s : State p) (i : CpuId) (prior : X86.Mem)
    {k pc : Nat} (hit : table.initial[k]? = some pc) :
    let init := start (store img prior) (slot k) s i [landing]
    Lands init i (slot k) pc ∧
    ∀ u, Reachable (machine p i true) init u →
      ∀ j, j < table.initial.length → read u j ∈ table.targets := by
  intro init
  have land : Lands init i (slot k) pc := (((receipt hit).2 prior).2.2.2 p s i).1
  have bound : Binding (machine p i true) init table read (fun _ _ => False) := by
    constructor
    · intro j target entry
      exact ((receipt entry).2 prior).2.1
    · intro u l v j reach step _
      have same : v.memory = u.memory := land.1.stepGuar u l v reach step
      exact .inl (congrArg (fun m => (pointer (slot j)).load m 0) same)
  refine ⟨land, fun u reach j lt => ?_⟩
  apply included (actual := fun v => some (read v j)) (by decide +kernel) bound _ u _ reach rfl
  exact fun _ _ _ eq => ⟨j, lt, Option.some.inj eq⟩

-- Start at any landing and independently reselect any of the three slots.
private theorem resolvedAt {p : Platform} (s : State p) (i : CpuId) (prior : X86.Mem)
    {k pc : Nat} (hit : table.initial[k]? = some pc) {u : State p}
    (reach : Reachable (machine p i true) (start (store img prior) (slot k) s i [landing]) u)
    {j : Nat} (lt : j < rows.length) :
    LinkedDispatch.Resolved (program table.initial) graph 0 call j (read u j) := by
  have land := (((receipt hit).2 prior).2.2.2 p s i).1
  exact LinkedDispatch.resolve (slot := slot) (prior := prior) (name := none)
    (r := ⟨0, 1, 0, [], [.known 0 table], []⟩) (by decide +kernel) rfl (by decide)
    rfl rfl (by decide +kernel) receipts (by decide +kernel) rfl land.1 reach lt

-- The loaded address becomes the active SSA callee, with a separate
-- fresh-stack contract for that same entry and control state.
example {p : Platform} (s : State p) (i : CpuId) (prior : X86.Mem)
    {k pc : Nat} (hit : table.initial[k]? = some pc) {u : State p}
    (reach : Reachable (machine p i true) (start (store img prior) (slot k) s i [landing]) u)
    {j : Nat} (lt : j < rows.length)
    {d : Solver.Machine.DeviceSpec} (t : ReadOnly.State p d)
    (bind : Klean.Llvm.Effect.Hardware.Binding) (rt after : Rt)
    (current : (t.cpus i).arch.2.current = 0)
    (here : (t.cpus i).control = .running ⟨caller, entryBlock, rt⟩) :
    ∃ x, ReadOnly.Transfer (program table.initial) i t .tau (ReadOnly.switch t i
      ⟨read u j, (0, Klean.Llvm.Effect.resume ⟨caller, entryBlock, rt⟩ [] after) ::
        (t.cpus i).arch.2.saved⟩ x) ∧
      ContractSatisfied (ReadOnly.machine (program table.initial) p d bind i)
        (ReadOnly.switch t i ⟨read u j, []⟩ x)
        (ReadOnly.contract (program table.initial) p d bind i) :=
  (resolvedAt s i prior hit reach lt).invoke (name := none) programVerified current here rfl bind [] rt after

-- The middle slot takes a branch before returning. Both outer slots
-- point at the same cheaper body, but the caller must budget for either.
private def longer : Fn := { handler "right" with blocks :=
  [⟨"entry", [], .br "end"⟩, ⟨"end", [], .ret none⟩] }

private def rootEntry (limit : Nat) : Budget.Entry :=
  ⟨⟨0, caller, [("%fp", table.initial)]⟩, [], limit⟩

private def bounded (limit : Nat) : Budget.Code := .fork leftPC
  (.leaf 0 (rootEntry limit))
  (.fork rightPC (.leaf leftPC ⟨⟨1, handler "left", []⟩, [], 1⟩)
    (.leaf rightPC ⟨⟨2, longer, []⟩, [("entry", 1)], 2⟩))

private theorem verified : Budget.Verified (bounded 5) :=
  Budget.verified (g := graph) (by decide +kernel)

example : Budget.checkPart graph (bounded 4) (bounded 4) = false := by decide +kernel

-- Start at slot zero and reselect the duplicate at slot two. Even though
-- five steps were reserved, the push and any counted suffix fit in four.
example {p : Platform} (s : State p) (i : CpuId) (prior : X86.Mem) {u : State p}
    (reach : Reachable (machine p i true) (start (store img prior) (slot 0) s i [landing]) u)
    {d : Solver.Machine.DeviceSpec} (base : ReadOnly.State p d)
    (bind : Klean.Llvm.Effect.Hardware.Binding) (rt after : Rt) :
    let f : Klean.Llvm.Effect.Frame := ⟨caller, entryBlock, entryState caller [] rt⟩
    let root := ReadOnly.switch base i ⟨0, []⟩ (.running f)
    ∃ t, (t.cpus i).arch.2.current = read u 2 ∧
      Budget.counted (bounded 5) bind i (root, 0) .tau (t, 1) ∧
      ∀ tr z n, InstSteps (Budget.counted (bounded 5) bind i) (t, 0) tr (z, n) →
        1 + n + Budget.total (bounded 5) i z ≤ 4 := by
  intro f root
  obtain ⟨x, entered, sat⟩ := verified 0 (rootEntry 5) rfl [] rt
  have eq : x = .running f := Option.some.inj entered.symm
  subst x
  have contract := sat p d bind i base
  have land := (((receipt (k := 0) (pc := leftPC) rfl).2 prior).2.2.2 p s i).1
  have ordered : LinkedDispatch.matchesImport (bounded 5).image 0 call slot rows = true :=
    by decide +kernel
  have current : (root.cpus i).arch.2.current = 0 := by
    simp [root, ReadOnly.switch, Solver.Machine.DMA.update]
  have here : (root.cpus i).control = .running f := by
    simp [root, ReadOnly.switch, Solver.Machine.DMA.update]
  have lt : 2 < rows.length := by decide +kernel
  have selected : read u 2 = leftPC := (Option.some.inj
    (LinkedDispatch.loadAt (prior := prior) receipts ordered rfl land.1 reach lt)).symm
  have budget := LinkedDispatch.budgetAt (prior := prior) (s := root) (slot := slot)
    (call := call) (name := none) (rest := []) receipts (by rw [current]; exact ordered)
    rfl land.1 reach lt verified contract (.refl _) here rfl rfl rfl [] rt after
  obtain ⟨b, y, found, _, _, _, count, _, bound⟩ := budget
  have limit : Budget.total (bounded 5) i root = 5 := contract.initPre
  change (bounded 5).lookup (read u 2) = some b at found
  rw [selected] at found
  have cost : b.limit = 1 := by cases Option.some.inj found; rfl
  refine ⟨_, ?_, (count 0 1).mpr rfl, ?_⟩
  · simp [ReadOnly.switch, Solver.Machine.DMA.update, read]
  intro tr z n path
  have le := bound tr z n path
  rw [current, cost, limit] at le
  change n + Budget.total (bounded 5) i z + 1 + (2 - 1) ≤ 5 at le
  omega

end IndirectArray
