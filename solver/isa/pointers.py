"""Bind aligned data words to x86-64 landing instructions and checked bodies."""
from collections import Counter, defaultdict
from hashlib import sha256
import json
from pathlib import Path
import struct
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
LANDING = bytes.fromhex("f30f1efa")


def inventory(raw, entries):
    """Section membership and symbol discovery only propose slot addresses."""
    off, = struct.unpack_from("<Q", raw, 40)
    stride, count = struct.unpack_from("<HH", raw, 58)
    if not off:
        return {}, {}
    if stride < 64:
        raise ValueError("invalid section table")
    if not count:
        count, = struct.unpack_from("<Q", raw, off + 32)
    if off + count * stride > len(raw):
        raise ValueError("truncated section table")
    slots, symbols = {}, {}
    for i in range(count):
        kind, flags, va, start, size = struct.unpack_from("<IQQQQ", raw, off + stride*i + 4)
        if kind in (2, 11):  # SYMTAB or DYNSYM
            width, = struct.unpack_from("<Q", raw, off + stride*i + 56)
            if width != 24 or size % width or start + size > len(raw):
                raise ValueError("invalid symbol table")
            for j in range(size // width):
                info, section, pc, extent = struct.unpack_from("<BxHQQ", raw, start + j*width + 4)
                if info & 15 == 2 and 0 < section < min(count, 0xff00) and extent:
                    symbols.setdefault((pc, extent), (i, j))
        if kind != 1 or flags & 6 != 2:  # allocated, non-instruction PROGBITS
            continue
        if start + size > len(raw):
            raise ValueError("truncated data section")
        for j in range(-va % 8, size - 7, 8):
            pc, = struct.unpack_from("<Q", raw, start + j)
            if pc in entries and slots.setdefault(va + j, pc) != pc:
                raise ValueError("conflicting slot proposals")
    return slots, symbols


def load_map(raw, elf, *, physical=False):
    entry, off = struct.unpack_from("<QQ", raw, 24)
    stride, count = struct.unpack_from("<HH", raw, 54)
    loads = {}
    lines = [f"def binary : File := load_map% {json.dumps(str(elf), ensure_ascii=False)}"]
    for i in range(count):
        kind, flags, start, va, pa, size, mem = struct.unpack_from("<II5Q", raw, off + i*stride)
        base = pa if physical else va
        if kind == 1:
            loads[i] = (base, start, size, flags)
            fields = f"{start}, {size}, {base}, {mem}, {str(bool(flags & 2)).lower()}"
            lines.append(f"def seg{i} : Mapping := ⟨{fields}⟩")
    if not loads:
        raise ValueError("missing load segments")
    def segment(i):
        return f"seg{i}.segment binary {str(bool(loads[i][3] & 1)).lower()}"

    segments = ", ".join(map(segment, loads))
    defs = ", ".join(f"seg{i}" for i in loads)
    lines.extend([f"def segments : List Segment := [{segments}]",
                  f"def image : Image := ⟨{entry}, segments⟩",
                  f"theorem parsed : parse binary.bytes {str(physical).lower()} = some image := by",
                  f"  apply File.parsed (off := {off}) (stride := {stride}) (count := {count})",
                  "  · decide +kernel",
                  "  · simp only [headers, header, File.le_eq, File.length] <;> rfl",
                  f"  · simp only [check, segments, {defs}, Mapping.segment, List.all_cons, "
                  "List.all_nil, File.segment_size] <;> decide +kernel"])
    for i in loads:
        lines.extend([f"theorem ok{i} : seg{i}.ok binary := by decide +kernel",
                      f"theorem mem{i} : {segment(i)} ∈ image.segments := by",
                      "  simp [image, segments]"])
    return loads, lines


def header(raw, elf):
    loads, lines = load_map(raw, elf)
    return loads, ["import Solver.Certificate.LinkedPointer", "import Solver.AxiomGate",
                   "open Solver.Machine.Image Solver.Binary.Artifact Solver.EndToEnd.LinkedPointer",
                   "noncomputable section", "set_option maxHeartbeats 0",
                   "set_option maxRecDepth 8192", *lines]


def locate(loads, addr, size):
    for idx, (base, off, length, flags) in loads.items():
        if base <= addr and addr + size <= base + length:
            return idx, off + addr - base, flags
    return None


def body(row):
    if "widths" not in row:
        return []
    data = bytes.fromhex(row["bytes"])
    pos, parts = 0, []
    for n in row["widths"]:
        parts.append(list(data[pos:pos+n]))
        pos += n
    if pos != len(data):
        raise ValueError("incomplete target partition")
    return parts


def replay(elf, work, ranges, blocks, digest):
    raw = elf.read_bytes()
    if sha256(raw).hexdigest() != digest:
        raise ValueError("ELF changed before pointer replay")
    entries = defaultdict(set)
    for (pc, _), names in ranges.items():
        entries[pc].update(names)
    slots, symbols = inventory(raw, entries)
    loads, lines = header(raw, elf)
    lines.insert(0, "import Solver.EndToEnd.LinkedInterleave")
    # Only a unique extent can stand for the complete destination.
    extents = Counter(pc for pc, _ in ranges)
    checked = {int(r["pc"], 16): r for r in blocks
               if "extent" not in r and extents[int(r["pc"], 16)] == 1}
    groups, missed = defaultdict(list), Counter()
    for addr, pc in sorted(slots.items()):
        data = locate(loads, addr, 8)
        text = locate(loads, pc, 4)
        if not data or int.from_bytes(raw[data[1]:data[1]+8], "little") != pc:
            missed["unbacked_slot"] += 1
        elif not text or not text[2] & 1:
            missed["no_executable_target"] += 1
        elif raw[text[1]:text[1]+4] != LANDING:
            missed["no_landing"] += 1
        else:
            row = dict(slot=hex(addr), pc=hex(pc), symbols=sorted(entries[pc]), residual=[])
            if pc in checked:
                block = checked[pc]
                table, symbol = symbols[pc, block["size"]]
                row.update(widths=block["widths"], bytes=block["bytes"], exit=block["exit"],
                           table=table, symbol=symbol)
                if "steps" in block:
                    row["steps"] = block["steps"]
            groups[data[0], text[0]].append(row)
    receipts = []
    batches = 0
    for (d, t), rows in sorted(groups.items()):
        for j in range(0, len(rows), 32):
            part = rows[j:j+32]
            name = f"cert{batches}"
            vals = ", ".join(f"⟨{r['slot']}, {r['pc']}, {body(r)}, "
                             f"{r.get('table', 0)}, {r.get('symbol', 0)}⟩" for r in part)
            lines.extend([f"def rows{batches} : List Row := [{vals}]",
                          f"theorem {name} : ∀ r ∈ rows{batches}, Receipt binary image r :=",
                          f"  batch parsed ok{d} mem{d} ok{t} mem{t} (by decide +kernel)",
                          f"run_cmd unless Klean.constantOk (← Lean.getEnv) ``{name} do "
                          'throwError "pointer audit failed"'])
            # Recheck the proposed limits in slot order on the loaded store.
            limits = ", ".join(f"some {r['steps']}" if "steps" in r else "none" for r in part)
            bound = f"{name}_bound"
            lines.extend([f"def limits{batches} : List (Option Nat) := [{limits}]",
                          f"theorem {bound} : ∀ k (h : k < rows{batches}.length) n, "
                          f"limits{batches}[k]? = some (some n) → Bounded image rows{batches}[k] n :=",
                          f"  batchBounds {name} (by decide +kernel)",
                          f"run_cmd unless Klean.constantOk (← Lean.getEnv) ``{bound} do "
                          'throwError "pointer bound audit failed"'])
            # Lean rechecks each proposed fair exit against the graph policy.
            flags = ", ".join(str("steps" in r).lower() for r in part)
            exit_name = f"{name}_exit"
            lines.extend([f"def exits{batches} : List Bool := [{flags}]",
                          f"theorem {exit_name} : ∀ k (h : k < rows{batches}.length), "
                          f"exits{batches}[k]? = some true → SlotExit image rows{batches}[k] :=",
                          f"  batchExits {name} (by decide +kernel)",
                          f"run_cmd unless Klean.constantOk (← Lean.getEnv) ``{exit_name} do "
                          'throwError "pointer exit audit failed"'])
            for k, row in enumerate(part):
                if "steps" in row:
                    row.update(exit_theorem=exit_name, exit_index=k)
                    row.update(bound_theorem=bound, bound_index=k)
                receipts.append(dict(row, theorem=name))
            batches += 1
    proof = work / "Pointers.lean"
    code = "\n".join(lines) + "\n"
    proof.write_text(code)
    subprocess.run(["lake", "env", "lean", "-j2", "-DwarningAsError=true", proof],
                   cwd=ROOT, check=True, stdout=sys.stderr)
    if proof.read_text() != code or elf.read_bytes() != raw:
        raise ValueError("pointer replay input changed")
    if len(receipts) + missed.total() != len(slots):
        raise ValueError("incomplete pointer inventory")
    ledger = work / "pointers.jsonl"
    ledger.write_text("".join(json.dumps(r, sort_keys=True) + "\n" for r in receipts))

    def tiers(rows):
        return dict(Extracted=len(slots), LocallyCertified=len(rows),
                    ConditionallyMachineVerified=len(rows), ClosedForProperty=len(rows))

    full = [r for r in receipts if "widths" in r]
    bounded = [r for r in receipts if "steps" in r]
    step_bound = dict(property="At most the recorded instructions to a return or direct jump, "
                               "without interference",
                      tiers=tiers(bounded), largest=max((r["steps"] for r in bounded), default=0),
                      targets=len({r["pc"] for r in bounded}))
    fair_exit = dict(property="The selected CPU leaves the range in every weakly fair run from "
                              "the slot transfer, under interference preserving code and RIP",
                     tiers=tiers(bounded), targets=len({r["pc"] for r in bounded}))
    return dict(unit="aligned absolute slot matching a sized function entry",
                landing=tiers(receipts), write_exclusion=tiers(full), missed=missed,
                targets=len({r["pc"] for r in receipts}), complete_targets=len({r["pc"] for r in full}),
                step_bound=step_bound, fair_exit=fair_exit, landing_only=len(receipts) - len(full),
                with_body=sum(len(r["widths"]) > 2 for r in full),
                exits=Counter(r["exit"] for r in full), batches=batches,
                proof_sha256=sha256(code.encode()).hexdigest(),
                receipts_sha256=sha256(ledger.read_bytes()).hexdigest())
