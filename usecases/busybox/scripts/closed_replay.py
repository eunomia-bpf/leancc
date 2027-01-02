"""Check one linked echo invocation on a pre-initialized null descriptor.

The boot layout and observation offsets below describe the BusyBox, musl
1.2.5 and Linux 7.4 fixture. Exploration proposes instruction lengths only.
The proof embeds all three files again and starts from the initial state.
It executes the call in __x64_sys_exit_group and stops at the entry of
do_group_exit in kernel mode with RDI = 0. The addresses come from the ELF
symbol table and the proof checks their names and extents on the same file.
"""
import argparse
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "solver/isa"))
import imports
import linked_array
import pointers
import translated
from extract_asm_regions import Elf


BIAS = 0x70000000
OPEN = """
open Solver.EndToEnd
open Solver.EndToEnd.LinkedWrite (Boot Route)
open Solver.Binary.Artifact Solver.Certificate.LinkedArray
set_option maxHeartbeats 0
set_option maxRecDepth 32768
"""


def symbols(path):
    out = subprocess.check_output(["nm", "-n", path], text=True)
    result = {}
    for line in out.splitlines():
        fields = line.split()
        if len(fields) == 3:
            result.setdefault(fields[2], int(fields[0], 16))
    return result


# Fixture assumption: file_operations.write is 32 bytes into null_fops in this build.
SLOT = 32
HANDOFF = {"table": "null_fops", "service": "write_null",
           "caller": "__x64_sys_exit_group", "callee": "do_group_exit"}


def handoff(path):
    """Propose symbol entries and the slot's segment; Lean checks both."""
    elf = Elf(path)
    wanted = {name: 1 if role == "table" else 2 for role, name in HANDOFF.items()}
    syms = linked_array.symbols(elf, wanted)
    found = {role: syms[name] for role, name in HANDOFF.items()}
    slot = found["table"]["addr"] + SLOT
    off, = struct.unpack_from("<Q", elf.data, 32)
    stride, count = struct.unpack_from("<HH", elf.data, 54)
    for i in range(count):
        kind, _, _, va, _, size = struct.unpack_from("<II4Q", elf.data, off + i*stride)
        if kind == 1 and va <= slot and slot + 8 <= va + size:
            return found | {"load": i}
    raise ValueError("unbacked function-pointer slot")


def handoff_source(found):
    literal = {role: linked_array.literal(found[role]) for role in HANDOFF}
    return f"""
def handoff : LinkedWrite.Handoff where
  table := {literal["table"]}
  offset := {SLOT}
  load := {found["load"]}
  service := {literal["service"]}
  caller := {literal["caller"]}
  callee := {literal["callee"]}
"""


def initial(names, images, rows):
    client, lib, kernel = names
    va, pa = images[2][1][0][1:3]
    limit = pa + 0x2000000
    task, files, table, fd, file, inode = [va + 0x1000000 + 4096*i for i in range(6)]
    meta, heap, tls, argv = 0x500100, 0x600000, 0x710000, 0x720000
    # musl mallocng layout. Active class zero group with slot zero available, slot one freed.
    words = [(argv, argv+16), (argv+16, int.from_bytes(b"echo", "little")),
             (client["bb_errno"], tls+52), (tls, tls),
             (BIAS+lib["__malloc_context"]+80, meta),
             (meta+16, heap), (meta+24, 1+(2 << 32)), (meta+32, 7),
             (heap, meta), (heap+8, 7)]
    for name in ("stdin", "stdout", "stderr"):
        words.append((BIAS+lib[f"__{name}_used"], BIAS+lib[f"__{name}_FILE"]))
    # Supervisor pointers are virtual. Boot.words uses physical addresses.
    # Seed current_task -> files -> fdtable -> fd[1] -> file -> null_fops.
    # The write pointer itself comes from the linked read-only data.
    words.extend((addr-va+pa, value) for addr, value in [
        (kernel["current_task"], task), (kernel["cpu_current_top_of_stack"], va+0x1200000),
        (kernel["cpu_tss_rw"]+4, va+0x1300000), (task+0x5d0, files), (files, 1),
        (files+32, table), (table, 64), (table+8, fd), (fd+8, file),
        (file, 0x240002 << 32), (file+8, kernel["null_fops"]), (file+32, inode),
        (inode, 0x21b6)])
    frozen = []
    for i, (_, loads, _) in enumerate(images):
        for _, virtual, physical, size, _, flags in loads:
            base = (virtual, BIAS + virtual, physical)[i]
            if flags & 1:
                frozen.append((base, base+size))
    # The unpatched alternative branch executes from a data segment.
    frozen.append((pa+0x7f9dad, pa+0x7f9dc0))
    freeze = ' || '.join(f'({lo} ≤ x.toNat && x.toNat < {hi})' for lo, hi in frozen)
    return f"""
def bootOf (client library kernel : LinkedWrite.Object) : Boot where
  client := client
  library := library
  kernel := kernel
  layout := ⟨{va}, {pa}, {limit}, 0, {kernel['entry_SYSCALL_64']}, {va+0xea}⟩
  bias := {BIAS}
  rows := [{', '.join(f'row{i}' for i in range(len(rows)))}]
  words := {words}
  frozen := fun x => {freeze}
  start := {client['run_applet_no_and_exit']}
  regs := {{ rdi := 2, rsi := {argv+16}, rdx := {argv}, rsp := 0x7fffffff0008 }}
  tls := {tls}
"""


def probe(paths, images, rows, names):
    """Search for decoded lengths using the loadable prefix of each file."""
    lines = ["import Solver.EndToEnd.LinkedWrite", OPEN]
    for i, r in enumerate(rows):
        vals = [r[k] for k in ("rela", "index", "site", "kind", "consumer_table",
                               "source", "provider_table", "target")]
        vals.extend([list(r["name"].encode()), r["pc"], r["size"]])
        lines.append(f"def row{i} : Solver.Binary.Import.Row := ⟨{', '.join(map(str, vals))}⟩")
    lines.append(initial(names, images, rows))
    lines.append("""
def tree (data : ByteArray) (pos : Nat) : Nat → Tree
  | 0 => .leaf 0
  | n+1 => if n < 32 then Id.run do
      let mut bits := 0
      for j in [:n+1] do
        bits := (bits <<< 8) + data[pos+n-j]!.toNat
      return .leaf bits
    else
      let half := (n+1)/2
      .node half (tree data pos half) (tree data (pos+half) (n+1-half))
termination_by n => n
decreasing_by all_goals omega

def explore : IO Unit := do""")
    for j, (path, (header, loads, _)) in enumerate(zip(paths, images)):
        segments = []
        for off, va, pa, size, mem, flags in loads:
            base = pa if j == 2 else va
            fields = f"{off}, {size}, {base}, {mem}, {str(bool(flags & 2)).lower()}"
            segments.append(f"(⟨{fields}⟩, {str(bool(flags & 1)).lower()})")
        end = max(off + size for off, _, _, size, _, _ in loads)
        lines.append(f'  let d{j} ← IO.FS.readBinFile {json.dumps(str(path), ensure_ascii=False)}')
        lines.append(f"  let o{j} : LinkedWrite.Object := ⟨⟨d{j}.size, tree d{j} 0 {end}⟩, "
                     f"{header[0]}, [{', '.join(segments)}]⟩")
    lines.append("""
  let b := bootOf o0 o1 o2
  let mut s := b.initial
  for j in [:1500] do
    let a := LinkedBlock.cpu s 0
    if a.rip == DESTINATION then
      IO.println s!"END {j} {a.regs.rdi}"
      break
    let mut hit := false
    for k in [:15] do
      if let some (_, t) := UserSegment.Physical.next b.map 0 s (k+1) then
        IO.println s!"{a.rip.toNat} {k+1}"
        s := t
        hit := true
        break
    unless hit do
      IO.println s!"BAD {j} {a.rip} {repr a.regs} {UserSegment.Physical.fetch b.map s 0 15}"
      break
#eval explore
""")
    return "\n".join(lines).replace("DESTINATION", str(names[2]["do_group_exit"]))


def route(trace, names):
    """Use the trace only to propose lengths. No successor is supplied to Lean."""
    client, _, kernel = names
    pcs, widths = map(list, zip(*trace))
    app = pcs.index(client["echo_main"])
    write, terminate = [i - 1 for i, pc in enumerate(pcs) if pc == kernel["entry_SYSCALL_64"]]
    perform = pcs.index(kernel["write_null"])
    restore = perform + 2  # ENDBR64 and the result move, before RET
    resume = pcs.index(pcs[write] + 2, restore)
    status = pcs.index(client["echo_main"] + 0xa3, resume)  # after SETNE %bpl
    call = len(trace) - 1
    cuts = [0, app, write, resume, status, terminate, call]
    counts = dict(zip(("dispatch", "request", "service", "compare", "finish", "terminate"),
                      (b - a for a, b in zip(cuts, cuts[1:]))))
    return f"""
def route : Route where
  dispatch := {widths[:app]}
  app := {pcs[app]}
  request := {widths[app:write]}
  number := 1
  fd := 1
  payload := [10]
  service := ⟨{pcs[perform]}, {widths[write:perform]}, {widths[perform:restore]},
    {widths[restore:resume]}⟩
  compare := {widths[resume:status]}
  statusPC := {pcs[status]}
  statusReg := .rbp
  finish := {widths[status:terminate]}
  exitNumber := 231
  terminate := {widths[terminate:call]}
  site := {pcs[call]}
  destination := {kernel["do_group_exit"]}
""", counts | {"call": 1}


def proof(paths, images, rows, names, proposal, found=None):
    """Bind parsed PT_LOAD tables, import receipts and the route to the same files."""
    lines = ["import Solver.EndToEnd.LinkedWrite", imports.certificate(*paths[:2], rows),
             OPEN, initial(names, images, rows)]
    for i, (ns, path) in enumerate(zip(("Client", "Provider", "Supervisor"), paths)):
        loads, declarations = pointers.load_map(path.read_bytes(), path, physical=i == 2)
        lines.append(f"namespace {ns}")
        if i == 2:
            lines.extend(declarations)
        segments = ", ".join(f"(seg{j}, {str(bool(flags & 1)).lower()})"
                             for j, (_, _, _, flags) in loads.items())
        lines.extend([
            f"def obj : LinkedWrite.Object := ⟨binary, {images[i][0][0]}, [{segments}]⟩",
            f"theorem valid : obj.valid {str(i == 2).lower()} := by",
            "  refine ⟨parsed, ?_⟩",
            "  simp only [obj, List.forall_mem_cons, List.not_mem_nil, false_implies,",
            "    implies_true, and_true]",
            "  decide +kernel",
            f"end {ns}"])
    receipts = ".nil"
    for i in reversed(range(len(rows))):
        receipts = f".cons match{i} ({receipts})"
    lines.extend([proposal, handoff_source(found or handoff(paths[2])), f"""
def boot := bootOf Client.obj Provider.obj Supervisor.obj
theorem boot_valid : boot.valid :=
  ⟨Client.valid, Provider.valid, Supervisor.valid, {receipts},
   by decide +kernel, by decide +kernel⟩

theorem nonempty : ∃ s, LinkedWrite.InitialEnv boot s :=
  LinkedWrite.nonempty boot_valid

theorem closed : LinkedWrite.Closed boot route handoff :=
  LinkedWrite.closed boot_valid (by decide +kernel) (by decide +kernel)

run_cmd do
  unless Klean.constantOk (← Lean.getEnv) ``nonempty do throwError "invalid initial state proof"
  unless Klean.constantOk (← Lean.getEnv) ``closed do throwError "invalid route proof"
"""])
    return "\n".join(lines)


def lean(source, directory, name):
    path = directory / name
    path.write_text(source)
    return subprocess.run(["lake", "env", "lean", "-j1", "-s131072", "-DwarningAsError=true", path],
                          cwd=ROOT, env=dict(os.environ, LAKE_JOBS="1", LEAN_NUM_THREADS="1"),
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)


def inputs(paths):
    data = [p.read_bytes() for p in paths]
    images = list(map(translated.layout, data))
    names = list(map(symbols, paths))
    required = {"malloc", "write", "free", "exit"}
    rows = [r for r in imports.proposals(*data[:2]) if r["name"] in required]
    if {r["name"] for r in rows} != required:
        raise ValueError("incomplete dynamic imports")
    return images, rows, names


def discover(paths, directory):
    images, rows, names = inputs(paths)
    result = lean(probe(paths, images, rows, names), directory, "Explore.lean")
    if result.returncode:
        raise RuntimeError(result.stdout)
    *steps, end = result.stdout.splitlines()
    if not end.startswith(f"END {len(steps)} "):
        raise ValueError(f"no supervisor handoff: {end}")
    return route([tuple(map(int, line.split())) for line in steps], names)


def replay(paths, directory, witness):
    proposal, counts = witness
    images, rows, names = inputs(paths)
    source = proof(paths, images, rows, names, proposal)
    result = lean(source, directory, "Closed.lean")
    if result.returncode:
        raise RuntimeError(result.stdout)
    return {
        "property": "echo writes one newline to fd 1, observes count 1 and requests exit with status 0",
        "tiers": dict(Extracted=1, LocallyCertified=1, ConditionallyMachineVerified=1,
                      ClosedForProperty=1),
        "lean_exit": result.returncode,
        "steps": sum(counts.values()),
        "route": counts,
        "boundaries": [
            "Boot.valid checks ELF load maps and the four dynamic imports",
            "InitialEnv fixes argv, TLS, allocator, stdio, task, stacks and descriptor table",
            "fd 1 is /dev/null; the run arrives at the write_null address",
            "Initially the eight bytes at null_fops + 32, taken to be the write member, "
            "encode write_null in one selected file-backed PT_LOAD and in RAM; other "
            "segments covering that address are not excluded, and the run does not "
            "show that dispatch read this slot",
            "The symbol addresses are checked; their ELF virtual windows are not "
            "bound to the bytes the boot mapping executes",
            "Unpatched linked vmlinux, sequential execution without interrupts",
            f"Executed the call in __x64_sys_exit_group and stopped at the address of "
            f"do_group_exit ({names[2]['do_group_exit']:#x}) in kernel mode with RDI = 0",
        ],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("busybox", "libc", "vmlinux"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    paths = [path.resolve() for path in (args.busybox, args.libc, args.vmlinux)]
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        report = replay(paths, directory, discover(paths, directory))
    print(json.dumps(report, sort_keys=True))


if __name__ == "__main__":
    main()
