"""Replay preserving IR summaries on whole loaded x86-64 function ranges.

The interleaved ledger from solver/isa/linked.py supplies proposals only.
The proof rechecks the ELF symbol, load window, graph and resource row.
Names guide selection and are not a proof of compiler correspondence.
"""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import sys

import resource_tx

sys.path.insert(0, str(resource_tx.ROOT / "solver" / "isa"))
import linked
import translated


def candidates(rows, ranges, ledger):
    """Only unambiguous names, one receipt per range, no assumed calls."""
    names = Counter(row["name"] for row in rows if row["unit"] != "*")
    symbols = Counter(name for group in ranges.values() for name in group)
    eligible = {r["name"]: r for r in rows
                if r["unit"] != "*" and names[r["name"]] == symbols[r["name"]] == 1
                and r.get("summary") == (0, 0, (0,), ()) and not r["open"]
                and r["blocks"] == [dict(acts=[], succ=[], ret=True)]}
    seen = set()
    for line in ledger.read_text().splitlines():
        proposal = json.loads(line)
        key = int(proposal["pc"], 16), proposal["size"]
        if key in seen or key not in ranges:
            continue
        matches = ranges[key] & eligible.keys()
        if len(matches) != 1:
            continue
        raw = bytes.fromhex(proposal["bytes"])
        widths = proposal["widths"]
        if len(raw) != key[1] or sum(widths) != len(raw) or not all(0 < w <= 15 for w in widths):
            raise ValueError("invalid instruction partition")
        chunks = []
        for width in widths:
            chunks.append(list(raw[:width]))
            raw = raw[width:]
        # Search hint only. Lean rejects a jump anywhere in the graph.
        if chunks[-1] == [0xc3] and all(c[0] not in (0xe9, 0xeb) for c in chunks):
            seen.add(key)
            yield key, eligible[matches.pop()], chunks


def replay(elf, ir, pack, resource, ledger, work):
    work.mkdir(parents=True, exist_ok=True)
    snapshot = elf.read_bytes()
    digest = hashlib.sha256(snapshot).hexdigest()
    header, loads, slots = translated.layout(snapshot)
    ranges = linked.inventory(elf)
    paths = [(p.relative_to(ir).as_posix(), p) for p in sorted(ir.rglob("*.ll"))]
    rules = resource_tx.summary.load_pack(pack)
    if not resource_tx.counters(rules, resource):
        raise ValueError("pack must bind a counter for this resource")
    rows, keys = resource_tx.analyze(paths, rules, resource, 16)
    proof = work / "CounterReplay.lean"
    receipts = []
    with proof.open("w") as out:
        print("import ElfData\nimport Solver.EndToEnd.LinkedInterleave\nimport Solver.AxiomGate",
              file=out)
        print("open Solver.EndToEnd Solver.EndToEnd.PreemptionClosure", file=out)
        for (pc, n), row, chunks in candidates(rows, ranges, ledger):
            j = translated.executable(loads, pc, n)
            if j is None or (pc, n) not in slots:
                continue
            table, slot = slots[pc, n]
            name = f"balance{len(receipts)}"
            fn = resource_tx.render_fn(row, keys)
            print(f"def {name}Fn : Solver.Resource.Fn := {fn}", file=out)
            print(f"theorem {name} : Receipt binary {table} {slot} {pc} {n} {chunks} "
                  f"{name}Fn ({name}Fn.blocks[0]'(by decide)) :=", file=out)
            print(f"  replay (LinkedGraph.replayInterleaved virtParsed virt{j}Valid virt{j}Mem",
                  file=out)
            print("    " + " ".join(["(by decide +kernel)"] * 4) + ")", file=out)
            print("    (by decide +kernel) rfl (by decide +kernel)", file=out)
            print(f"run_cmd unless Klean.constantOk (← Lean.getEnv) ``{name} do "
                  'throwError "counter audit failed"', file=out)
            receipts.append(dict(pc=hex(pc), size=n, symbol=row["name"], slot=slot,
                                 symbol_table=table, theorem=name, residual=[]))
    if receipts:
        image = translated.compile_image(elf, work, header, loads)
        translated.check_proof(work, proof)
    if elf.read_bytes() != snapshot:
        raise ValueError("ELF changed during replay")
    report = dict(property="Selected CPU dword preservation through RET at link addresses",
                  resource=resource, elf_sha256=digest, pack_sha256=linked.digest(pack),
                  proof_sha256=linked.digest(proof), unit="distinct nonempty STT_FUNC range",
                  tiers=dict(Extracted=len(ranges), LocallyCertified=len(receipts),
                             ConditionallyMachineVerified=len(receipts),
                             ClosedForProperty=len(receipts)))
    if receipts:
        report["image_proof_sha256"] = linked.digest(image)
    (work / "counter.json").write_text(json.dumps(dict(report, receipts=receipts), indent=2) + "\n")
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path)
    for arg in ("ir", "pack", "ledger", "work"):
        parser.add_argument("--" + arg, type=Path, required=True)
    parser.add_argument("--resource", required=True)
    args = parser.parse_args()
    args.work = args.work.resolve()
    print(json.dumps(replay(**vars(args))))
