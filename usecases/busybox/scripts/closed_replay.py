"""Check one linked echo invocation on /dev/null or /proc/self/comm.

The boot layout and observation offsets below describe the BusyBox, musl
1.2.5 and Linux 7.4 fixture. Exploration proposes instruction lengths only.
The proof embeds all three files again and starts from the initial state.
The null case stops in kernel mode with RDI = 0 at __x64_sys_exit_group + 13
(0xffffffff8105336d in this fixture), before executing call do_group_exit. The comm case stops after the
exit-code store at do_exit + 0x148.
"""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "solver/isa"))
import imports
import pointers
import translated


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


def initial(names, images, rows, comm=False):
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
    # Seed current_task -> files -> fdtable -> fd[1] -> file -> operations.
    # The write pointer itself comes from the linked read-only data.
    ops = "proc_pid_set_comm_operations" if comm else "null_fops"
    supervisor = [
        (kernel["current_task"], task), (kernel["cpu_current_top_of_stack"], va+0x1200000),
        (kernel["cpu_tss_rw"]+4, va+0x1300000), (task+0x5d0, files), (files, 1),
        (files+32, table), (table, 64), (table+8, fd), (fd+8, file),
        (file, 0x240002 << 32), (file+8, kernel[ops]), (file+32, inode),
        (inode, 0x81a4 if comm else 0x21b6)]
    if comm:
        pid, sig, lock, mm = [task + 4096*i for i in (6, 7, 8, 9)]
        # proc_inode.pid -> pid.tasks[PIDTYPE_PID] -> current.pid_links[0].
        # One live thread, empty pending queue, unlocked sighand, no group exit.
        # Seed distinct initial bytes so omitted stores cannot prove delivery or exit.
        supervisor.extend([
            (inode-0x48, pid), (pid+0x30, task+0x4c0), (task+0x28, 2),
            (task+0x5a8, int.from_bytes(b"echo", "little")),
            (task+0x5e0, sig), (task+0x5e8, lock), (task+0x45c, 42),
            (task+0x500, sig+16), (task+0x508, sig+16),
            (sig+16, task+0x500), (sig+24, task+0x500),
            (task+0x608, task+0x608), (task+0x610, task+0x608),
            (task+0x3d8, mm), (mm+0x74, 1),
            (sig, 1+(1 << 32)), (sig+8, 1+(1 << 32)),
            (sig+0x60, 0xff), (task+0x3f4, 0xff)])
    words.extend((addr-va+pa, value) for addr, value in supervisor)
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


def exit_call_pc(kernel):
    """Address of the call instruction, before control enters do_group_exit."""
    return kernel["__x64_sys_exit_group"] + 13


def probe(paths, images, rows, names, comm=False):
    """Search for decoded lengths using the loadable prefix of each file."""
    lines = ["import Solver.EndToEnd.LinkedWrite", OPEN]
    for i, r in enumerate(rows):
        vals = [r[k] for k in ("rela", "index", "site", "kind", "consumer_table",
                               "source", "provider_table", "target")]
        vals.extend([list(r["name"].encode()), r["pc"], r["size"]])
        lines.append(f"def row{i} : Solver.Binary.Import.Row := ⟨{', '.join(map(str, vals))}⟩")
    lines.append(initial(names, images, rows, comm))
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
    stop = names[2]["do_exit"] + 0x148 if comm else exit_call_pc(names[2])
    return "\n".join(lines).replace("DESTINATION", str(stop))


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
    cuts = [0, app, write, resume, status, terminate, len(trace)]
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
  terminate := {widths[terminate:]}
  destination := {exit_call_pc(kernel)}
""", counts


def output_route(trace, names, images):
    """Cut at instruction boundaries, including both sides of each byte store."""
    client, _, k = names
    pcs, widths = map(list, zip(*trace))
    app = pcs.index(client["echo_main"])
    store = pcs.index(pcs[app] + 0x64)
    write, terminate = [i - 1 for i, pc in enumerate(pcs) if pc == k["entry_SYSCALL_64"]]
    service = pcs.index(k["comm_write"])
    copy = pcs.index(k["_copy_from_user"] + 0x1f)
    setter = pcs.index(k["__set_task_comm"])
    deliver = pcs.index(k["memcpy_orig"] + 0x10c, setter)
    result = pcs.index(k["comm_write"] + 0x53)
    resume = pcs.index(pcs[write] + 2, result)
    caller = pcs.index(pcs[app] + 0x86, resume)
    status = pcs.index(pcs[app] + 0xa3, caller)
    group = pcs.index(k["do_group_exit"])
    zap = pcs.index(k["zap_other_threads"])
    exit_ = pcs.index(k["do_exit"])
    task = images[2][1][0][1] + 0x1000000
    sites = dict(source=0x600010, scratch=task+0x1ffe20, currentSlot=k["current_task"],
                 task=task, signal=task+0x7000, file=task+0x4000,
                 operations=k["proc_pid_set_comm_operations"], app=pcs[app],
                 writePC=pcs[write], service=pcs[service], copyPC=pcs[copy],
                 setName=pcs[setter], caller=pcs[caller], statusPC=pcs[status],
                 groupPC=pcs[group], zapPC=pcs[zap], exitPC=pcs[exit_])
    cuts = dict(dispatch=0, prepare=app, construct=store, request=store+1,
                select=write, copy=service, movsb=copy, resolve=copy+1,
                deliver=setter, store=deliver, result=deliver+1, restore=result,
                observeCount=resume, compare=caller, finish=status, terminate=terminate,
                recordGroup=group, enterExit=zap, exiting=exit_, exitStore=len(trace)-1)
    single = dict(construct=4, movsb=2, store=2, exitStore=7)
    fields = ["def route : LinkedWrite.OutputRoute where", "  payload := [10]"]
    fields.extend(f"  {key} := {value}" for key, value in sites.items())
    counts = {}
    for (key, start), end in zip(cuts.items(), [*cuts.values()][1:] + [len(trace)]):
        counts[key] = end - start
        if key in single:
            if widths[start:end] != [single[key]]:
                raise ValueError(f"unexpected store length at {key}")
        else:
            fields.append(f"  {key} := {widths[start:end]}")
    return "\n".join(fields), counts


def proof(paths, images, rows, names, proposal, comm=False):
    """Bind parsed PT_LOAD tables, import receipts and the route to the same files."""
    lines = ["import Solver.EndToEnd.LinkedWrite", imports.certificate(*paths[:2], rows),
             OPEN, initial(names, images, rows, comm)]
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
    slot = names[2]["proc_pid_set_comm_operations" if comm else "null_fops"] + 32
    target = list(names[2]["comm_write" if comm else "write_null"].to_bytes(8, "little"))
    suffix = "Output" if comm else ""
    lines.extend([proposal, f"""
def boot := bootOf Client.obj Provider.obj Supervisor.obj
theorem boot_valid : boot.valid :=
  ⟨Client.valid, Provider.valid, Supervisor.valid, {receipts},
   by decide +kernel, by decide +kernel⟩

theorem fileOperation :
    Solver.Machine.Image.fetch boot.ram (boot.layout.phys {slot}) 8 = {target} := by
  decide +kernel

theorem nonempty : ∃ s, LinkedWrite.InitialEnv boot s :=
  LinkedWrite.nonempty boot_valid

theorem closed : LinkedWrite.Closed{suffix} boot route :=
  LinkedWrite.closed{suffix} boot_valid (by decide +kernel)

run_cmd do
  unless Klean.constantOk (← Lean.getEnv) ``boot_valid do throwError "invalid boot proof"
  unless Klean.constantOk (← Lean.getEnv) ``fileOperation do throwError "invalid write slot"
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


def discover(paths, directory, comm=False):
    images, rows, names = inputs(paths)
    result = lean(probe(paths, images, rows, names, comm), directory, "Explore.lean")
    if result.returncode:
        raise RuntimeError(result.stdout)
    *steps, end = result.stdout.splitlines()
    if not end.startswith(f"END {len(steps)} "):
        raise ValueError(f"no supervisor handoff: {end}")
    trace = [tuple(map(int, line.split())) for line in steps]
    return output_route(trace, names, images) if comm else route(trace, names)


def replay(paths, directory, witness, comm=False):
    proposal, counts = witness
    images, rows, names = inputs(paths)
    source = proof(paths, images, rows, names, proposal, comm)
    result = lean(source, directory, "Closed.lean")
    if result.returncode:
        raise RuntimeError(result.stdout)
    report = {
        "property": "echo writes one newline to fd 1, observes count 1 and requests exit with status 0",
        "tiers": dict(Extracted=1, LocallyCertified=1, ConditionallyMachineVerified=1,
                      ClosedForProperty=1),
        "lean_exit": result.returncode,
        "steps": sum(counts.values()),
        "route": counts,
        "boundaries": [
            "Boot.valid checks ELF load maps and the four dynamic imports",
            "InitialEnv fixes argv, TLS, allocator, stdio, task, stacks and descriptor table",
            "fd 1 is /dev/null with null_fops.write = write_null",
            "Unpatched linked vmlinux, sequential execution without interrupts",
            f"Stopped at __x64_sys_exit_group + 13 ({exit_call_pc(names[2]):#x}) "
            "in kernel mode with RDI = 0, before executing call do_group_exit",
        ],
    }
    if comm:
        k = names[2]
        task = images[2][1][0][1] + 0x1000000
        report["property"] = ("echo constructs [10], writes it to /proc/self/comm, observes "
                              "count 1, computes status 0 and records group and task exit")
        report["boundaries"] = report["boundaries"][:2] + [
            "fd 1 is /proc/self/comm with proc_pid_set_comm_operations.write = comm_write",
            "Unpatched linked vmlinux, sequential execution without interrupts",
            "Visibility stops at current->comm in kernel RAM, without a later proc read",
            "Execution stops after the task exit-code store, before teardown completes",
        ]
        report["output"] = dict(user_buffer="0x600010", payload=[10], count=1,
                                copy="_copy_from_user REP MOVSB", setter="__set_task_comm",
                                backing=hex(task+0x5a8), before="echo",
                                current_comm=[10] + [0]*15, returned_via="SYSRET")
        report["exit"] = dict(exit_group=0, do_group_exit=hex(k["do_group_exit"]),
                              group_exit_code=0, SIGNAL_GROUP_EXIT=4, signal_flags=4,
                              do_exit=hex(k["do_exit"]), task_exit_code=0, PF_EXITING=4,
                              task_flags=12, mode="kernel", stop="do_exit + 0x148",
                              pc=hex(k["do_exit"]+0x148))
    return report


def totals(reports):
    return {tier: sum(r["tiers"][tier] for r in reports) for tier in reports[0]["tiers"]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("busybox", "libc", "vmlinux"):
        parser.add_argument(name, type=Path)
    parser.add_argument("--both", action="store_true", help="also check the task-name write")
    args = parser.parse_args()
    paths = [path.resolve() for path in (args.busybox, args.libc, args.vmlinux)]
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        report = replay(paths, directory, discover(paths, directory))
        if args.both:
            output = replay(paths, directory, discover(paths, directory, comm=True), comm=True)
            reports = [report, output]
            report = {"tiers": totals(reports), "executions": reports}
    print(json.dumps(report, sort_keys=True))


if __name__ == "__main__":
    main()
