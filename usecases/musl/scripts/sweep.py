#!/usr/bin/env python3
"""Replay the shared whole-build checkers on one musl compilation database."""
import argparse
from collections import Counter, defaultdict
from contextlib import ExitStack
import fcntl
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import tomllib

HERE = Path(__file__).resolve().parents[1]
ROOT = HERE.parents[1]
BIN = ROOT / ".lake/build/bin"
# Reuse the existing audited replay drivers, including their identity checks.
sys.path[:0] = [str(ROOT), str(ROOT / "solver/flow"), str(ROOT / "usecases/linux/scripts")]
from solver.isa.elf_projection import copy_entries
from solver.isa.linked import digest
from usecases.linux.scripts import sweep as whole
from usecases.musl.scripts.build import PIN, check_source, database
import buffer
import cache
import extract
import frames
import scc_summary
import ssa


def load(path):
    return json.loads(path.read_text())


def rows(path):
    with path.open() as stream:
        yield from map(json.loads, stream)


def flow(work, build, pack, lock, inventory, units):
    ir = work / "ir"
    subprocess.run([BIN / "klean-solve", "flow", "--work-dir", ir, "--pack", pack,
                    "--json", work / "flow.json"], cwd=ROOT, check=True)
    graph = work / "graph.jsonl"
    runs = []
    for phase in ("cold", "warm"):
        log = work / f"flow-{phase}.log"
        with log.open("w") as out:
            subprocess.run(["flock", lock, BIN / "klean-solve", "cache", "--work-dir", ir,
                            "--build-dir", build, "--pack", pack, "--cache", work / "flow.sqlite",
                            "--jobs", "2", "--graph-jsonl", graph], stdout=out, cwd=ROOT, check=True)
        runs.append(json.loads(log.read_text().splitlines()[-1]))
        if phase == "cold":
            cold_graph = graph.read_bytes()
        elif graph.read_bytes() != cold_graph:
            raise ValueError("Flow graph changed on warm replay")

    files = dict(cache.inputs(ir, build))
    active = Counter((str(files[r["unit"]]), r["name"], r["status"])
                     for r in rows(graph) if r["status"] != "inactive")
    if active != Counter((r["file"], r["fn"], r["verdict"])
                         for r in load(work / "flow.json")["verdicts"]):
        raise ValueError("Flow and cache disagree")
    verified = whole.machine_replay(work, build, pack, lock)
    framed, frame_report = frames.replay(work, build, pack, inventory, lock)
    tiers = whole.coverage(work, inventory, *runs, units, verified, framed)
    return dict(property="resource balance", tiers=tiers, frames=frame_report,
                statuses=Counter(r["status"] for r in rows(graph)),
                active=dict(functions=len(verified), theorem="Solver.EndToEnd.Flow.verified",
                            residual=["binaryBinding", "softwareContract"]),
                graph_sha256=sha256(cold_graph).hexdigest())


def assembly(work, lock, inventory, units, contracts):
    sites = work / "sites.jsonl"
    index = work / "asm-index.jsonl"
    subprocess.run(["flock", lock, BIN / "klean-solve", "asm", sites, "--json", work / "asm.json",
                    "--mapping", index], cwd=ROOT, check=True)
    asm = load(work / "asm.json")
    result = whole.ledger(work, inventory, asm, units, lock)
    result["reasons"] = asm["tcb_reasons"]
    unresolved = Counter()
    result["contracts"] = {name: Counter() for name in contracts}
    for site, row in zip(rows(sites), rows(index), strict=True):
        name = extract.asm_text(site).strip()
        if row["category"] == "PrivAsmTCB":
            unresolved[name] += 1
        if name not in contracts:
            continue
        rule = contracts[name]
        n = len(site["operands"])
        expected = [rule["output"], *rule["inputs"][:n]]
        expected.extend("~{" + c + "}" for c in site["clobbers"])
        matches = (1 <= n <= len(rule["inputs"]) and site["signature"] == rule["result"]
                   and set(rule["clobbers"]) <= set(site["clobbers"])
                   and site["constraints"].split(",") == expected)
        result["contracts"][name][row["category"] if matches else "interface_mismatch"] += 1
    result["unresolved_templates"] = dict(unresolved.most_common())
    return result


def blocker(fn, key, plans):
    """Diagnose absent receipts without promoting a search result to a proof."""
    if key in plans:
        return "SSA emission"
    if key in ("defined_stores", "access_order"):
        ops = {ins["op"] for _, _, ins in extract.instructions(fn)
               if key == "defined_stores" or not ssa.intrinsic(ins)}
        if ops & {"call", "call_asm", "callbr", "invoke", "extram"}:
            return "call or external effect"
        if "store" not in ops:
            return "no store"
        if key == "defined_stores":
            return "store source or shape"
        return "no load" if "load" not in ops else "access order or control flow"

    # The step-bound search also accepts scalar stores.
    allowed = ssa.SCALAR | {"ret", "br", "cbr", "switch", "unreachable"}
    if key == "step_bounds":
        allowed.add("store")
    modelled = ssa.lowered(fn)
    for _, _, ins in extract.instructions(fn):
        if modelled(ins):
            continue
        op = ins["op"]
        if op == "call":
            if ssa.intrinsic(ins):
                continue
            return "call " + (ins["callee"] or "<indirect>")
        if op == "call_asm":
            return "asm " + extract.asm_text(ins["site"])
        if op not in allowed:
            return op
    return "control flow"


def projections(work, build, lock, contracts, properties):
    pending, failures, streams = {}, {}, {}
    inventory, local = {}, defaultdict(dict)
    accesses, proofs = {}, []
    with ExitStack() as stack:
        for key, prop in properties.items():
            stem = key.replace("_", "-")
            receipts = rows(work / f"{stem}.jsonl")
            pending[key] = {(r["unit"], r["name"]): r for r in receipts}
            if len(pending[key]) != prop["tiers"]["LocallyCertified"]:
                raise ValueError(f"inconsistent {key} receipts")
            failures[key] = Counter()
            streams[key] = stack.enter_context((work / f"{stem}-gaps.jsonl").open("w"))
        for unit, path in cache.inputs(work / "ir", build):
            text = path.read_text()
            module = scc_summary.digest(text)
            relative = path.relative_to(work / "ir").as_posix()
            for fn in extract.iter_functions(text):
                name = fn["name"]
                identity = scc_summary.implementation_id(relative, module, fn)
                inventory[relative, name, identity] = (unit, name)
                plans = ssa.plans(fn)
                for key, receipts in pending.items():
                    receipt = receipts.pop((unit, name), None)
                    residual = receipt["residual"] if receipt else None
                    if residual == []:
                        # An explicit-address body differs from the SCC's by design.
                        local[key][unit, name] = (None if receipt.get("explicit_addresses")
                                                  else receipt["definition_sha256"])
                        continue
                    reason = ("residual " + ", ".join(residual) if residual
                              else blocker(fn, key, plans))
                    failures[key][reason] += 1
                    print(json.dumps(dict(unit=unit, name=name, reason=reason)), file=streams[key])
                if name in contracts:
                    if name in accesses:
                        raise ValueError(f"ambiguous buffer contract for {name}")
                    parts, uses = buffer.certificates(fn, contracts[name], len(proofs))
                    proofs.extend(parts)
                    accesses[name] = dict(unit=unit, accesses=uses)
    for key, prop in properties.items():
        tiers = prop["tiers"]
        if (pending[key] or len(inventory) != tiers["Extracted"]
                or len(local[key]) != tiers["ClosedForProperty"]
                or failures[key].total() + len(local[key]) != len(inventory)):
            raise ValueError(f"{key} receipts and gaps do not partition the inventory")
        prop["gaps"] = dict(sorted(failures[key].items(), key=lambda kv: (-kv[1], kv[0])))
    if accesses.keys() != contracts.keys():
        raise ValueError("missing buffer contract targets")
    with lock.open("a") as guard:
        fcntl.flock(guard, fcntl.LOCK_EX)
        cache.run_lean("import Solver.Llvm.Buffer\n" + "".join(proofs), len(proofs), cache.MEMORY_MIB)
    bounds = dict(property="fixed buffer access bounds and initialization",
                  tiers=whole.local_tiers(len(accesses), len(accesses)), functions=accesses,
                  theorem="Klean.Llvm.Buffer.check_sound")
    return bounds, inventory, local


def summarize_scc(graph, inventory, local, keys):
    """Compare roots on the same source inventory, keeping the two machines separate."""
    stats, bodies = graph["stats"], graph["rows"]
    identities = [(r["unit"], r["name"], r["implementation"]) for r in bodies]
    if (not stats["replayed"] or graph["required_frames"] or graph["owned"]
            or stats["functions"] != len(inventory) or len(bodies) != len(inventory)
            or set(identities) != inventory.keys()):
        raise ValueError("incomplete or mismatched SCC replay")
    sources = [inventory[i] for i in identities]
    result = {}
    for key in keys:
        field = "step_bound" if key == "step_bounds" else key
        prop = stats[field]
        after = prop["after"]
        memory = key in ("defined_stores", "access_order")
        checked = {i for i, r in enumerate(bodies) if field in r}
        roots = {i for i in checked if not memory or bodies[i][field]["relevant"]}
        # Memory replay also checks supporting implementations without
        # the requested footprint. Only relevant roots earn coverage.
        for i in checked:
            row = bodies[i]
            if (row[field]["residual"] != [] or not row.get("definition_sha256")
                    or local[key].get(sources[i]) not in (None, row["definition_sha256"])
                    or any(not s["targets"] or s["needs_ownership"] or not checked.issuperset(s["targets"])
                           for s in row["sites"])):
                raise ValueError(f"incomplete SCC {key} certificate")
        if (after["Extracted"] != len(inventory)
                or any(after[t] != len(roots) for t in
                       ("LocallyCertified", "ConditionallyMachineVerified", "ClosedForProperty"))
                or after.get("supporting_bodies", 0) != len(checked - roots)
                or after["callers_with_imports"] != sum(bool(bodies[i]["sites"]) for i in roots)):
            raise ValueError(f"inconsistent SCC {key} counts")
        closed = {sources[i] for i in roots}
        leaves = local[key].keys()
        result[key] = dict(property=prop["property"], machine=prop["machine"], theorem=prop["theorem"],
                           tiers=after, both=len(closed & leaves),
                           local_only=[dict(unit=u, name=n) for u, n in sorted(leaves - closed)],
                           scc_only=[dict(unit=u, name=n) for u, n in sorted(closed - leaves)])
    return result


def scc(work, lock, inventory, local):
    result = dict(properties={}, receipts_sha256={})
    for filename, flags, keys in [("scc.json", [], ("read_only", "step_bounds")),
                                  ("scc-memory.json", ["--memory"], ("defined_stores", "access_order"))]:
        path = work / filename
        subprocess.run(["flock", lock, BIN / "klean-solve", "flow", "scc", *flags,
                        "--work-dir", work / "ir", "--json", path], cwd=ROOT, check=True)
        graph = load(path)
        result["properties"].update(summarize_scc(graph, inventory, local, keys))
        result["receipts_sha256"][filename] = digest(path)
        for key in ("functions", "components", "recursive", "open_sites", "resolved_indirect"):
            if result.setdefault(key, graph["stats"][key]) != graph["stats"][key]:
                raise ValueError("inconsistent SCC graphs")
    return result


def linked(work, build, lock, artifact, commands):
    path = work / "linked.json"
    subprocess.run(["flock", lock, BIN / "klean-solve", "asm", "--linked", artifact,
                    "--load-bias", "0x400000", "--ssa-dir", work / "ir",
                    "--snapshot-build", build, "--json", path], cwd=ROOT, check=True)
    return summarize_linked(path, build, artifact, commands)


def summarize_linked(path, build, artifact, commands):
    report = load(path)
    entries = report.pop("entries")
    copied = copy_entries(report, entries)

    def closed(row):
        return (row.get("residual") == [] or row.get("boundary", {}).get("residual") == []
                or row.get("frame", {}).get("residual") == [] or row["address"] in copied)

    frames = [r["frame"] for r in entries if "frame" in r]
    for cut, label in [(False, "through_return"), (True, "syscall_cut")]:
        n = sum(f["syscall_cut"] == cut and f["residual"] == [] for f in frames)
        if n != report["frame"][label]["ClosedForProperty"]:
            raise ValueError("inconsistent stack receipts")
    restored = [f for f in frames if f["callee_saved"]]
    if (len(restored) != report["frame"]["callee_saved"]["ClosedForProperty"]
            or any(f["syscall_cut"] or f["residual"] for f in restored)):
        raise ValueError("inconsistent callee-saved receipts")
    if (sum("ssa" in f and not f["syscall_cut"] for f in frames) != report["frame"]["paired"]
            or sum(f["has_simd"] for f in frames) != report["frame"]["simd_graphs"]
            or sum(f["call_depth"] > 0 for f in frames) != report["frame"]["direct_callers"]
            or sum(f["call_depth"] > 1 for f in frames) != report["frame"]["nested_callers"]):
        raise ValueError("inconsistent stack summaries")

    image = report["frame"].get("ssa_image", {})
    if any(str(j) not in image for body in image.values() for j in body["imports"]):
        raise ValueError("missing SSA import")
    for frame in frames:
        if "ssa" in frame:
            pair = frame["ssa"]
            body = image.get(str(pair["index"]))
            if frame["syscall_cut"] or not body or any(pair[k] != v for k, v in body.items()):
                raise ValueError("stack pair differs from its SSA image")

    observations = [r["boundary"] for r in entries if "boundary" in r]
    for kind in ("syscall", "ret", "tail"):
        receipts = [r for r in observations if r["kind"] == kind and r["residual"] == []]
        if (len(receipts) != report["boundary"][kind]["ClosedForProperty"]
                or sum("ssa" in r for r in receipts) != report["boundary"]["paired"][kind]):
            raise ValueError("inconsistent boundary receipts")
    if (len({r["address"] for r in entries}) != report["tiers"]["Extracted"]
            or sum("ssa" in r and r.get("residual") == [] and not r.get("stack_pushes")
                   for r in entries) != report["paired_read_only"]
            or sum("rank" in r for r in entries) != report["bounded_leaves"]
            or sum(bool(r.get("stack_pushes")) for r in entries) != report["stack_graphs"]
            or report["read_only"] + report["stack_graphs"] != report["tiers"]["ClosedForProperty"]
            or sum(r.get("residual") == [] for r in entries) != report["tiers"]["ClosedForProperty"]
            or sum("ssa" in r or "ssa" in r.get("boundary", {}) or "ssa" in r.get("frame", {})
                   for r in entries) != report["paired_entries"]
            or sum(map(closed, entries)) != report["LinkedBinaryClosed"]):
        raise ValueError("inconsistent linked receipts")
    # Object symbols provide provenance only. The proof starts at the
    # linked PC and never assumes a source-to-instruction correspondence.
    symbols = defaultdict(list)
    for row in entries:
        for name in row["symbols"]:
            symbols[name].append(row)
    units = {}
    for command in commands:
        if not command["file"].endswith((".s", ".S")):
            continue
        lines = subprocess.check_output(["readelf", "-Ws", build / command["output"]], text=True)
        names = {x[7] for line in lines.splitlines() if len(x := line.split()) >= 8
                 and x[3] == "FUNC" and x[6].isdigit()}
        units[command["file"]] = {
            name: [dict(address=r["address"], closed=closed(r)) for r in symbols[name]]
            for name in sorted(names)}
    report["assembly_symbols"] = units
    report["sha256"] = digest(artifact)
    report["receipts_sha256"] = digest(path)
    return report


def run(build, work, lock, properties, artifact=None):
    # Re-emission may replace intermediate IR. Never reuse proof receipts.
    work.mkdir(parents=True, exist_ok=True)
    if any(p.name != "ir" for p in work.iterdir()):
        raise ValueError("expected a fresh report directory")
    config = tomllib.loads((HERE / "klean.toml").read_text())
    db, pack = build / config["compile_commands"], HERE / config["flow_pack"]
    syscall = HERE / "packs/syscall.toml"
    spec = tomllib.loads(properties.read_text())
    contracts = tomllib.loads(syscall.read_text())["asm"]
    if set(spec["ssa"]) != ssa.PROPERTIES.keys() or config["targets"]:
        raise ValueError("expected whole-build SSA replay")
    paths = [db, pack, syscall, properties, HERE / "klean.toml"]
    if artifact:
        paths.extend([artifact, build / "config.mak", HERE / "musl-pin.json"])
    before = {p: p.read_bytes() for p in paths}
    commands = load(db)
    if artifact:
        check_source(build.parent)
        if commands != database(build):
            raise ValueError("database differs from the linked build")
    standalone = [e["file"] for e in commands if e["file"].endswith((".s", ".S"))]
    scope = defaultdict(Counter, locked_kinds={}, issued=Counter())
    units = {e["file"]: scope for e in commands if e["file"].endswith(".c")}
    if not units or len(units) + len(standalone) != len(commands):
        raise ValueError("unexpected compilation database")
    subprocess.run([BIN / "klean-extract", "llvm", "--build-dir", build, "--work-dir", work / "ir",
                    "--pack", pack, "--jobs", "4", "--json", work / "extract.json",
                    "--layout-jsonl", work / "layouts.jsonl", "--asm-jsonl", work / "sites.jsonl"],
                   cwd=ROOT, check=True)
    inventory = load(work / "extract.json")
    snapshot = whole.snapshot(work)
    definitions = sum(line.startswith("define ") for _, p in cache.inputs(work / "ir", build)
                      for line in p.read_text().splitlines())
    if inventory["tus_parsed"] != len(units) or definitions != inventory["functions_total"]:
        raise ValueError("incomplete C inventory")
    report = dict(inputs={p.name: sha256(data).hexdigest() for p, data in before.items()},
                  c_units=len(units), standalone_assembly=standalone,
                  functions=definitions, unknown_ops=inventory["ops_unknown"])
    if artifact:
        report["linked"] = linked(work, build, lock, artifact, commands)
        report["LinkedBinaryClosed"] = report["linked"]["LinkedBinaryClosed"]
    forward = work / "cutpoints.json"
    subprocess.run(["flock", lock, BIN / "klean-solve", "flow", "--work-dir", work / "ir",
                    "--snapshot-build", build, "--cutpoints", forward], cwd=ROOT, check=True)
    report["cutpoints"] = load(forward)
    if any(t["Extracted"] != definitions for t in report["cutpoints"].values()):
        raise ValueError("incomplete cutpoint replay")
    report["flow"] = flow(work, build, pack, lock, inventory, units)
    report["assembly"] = assembly(work, lock, inventory, units, contracts)
    report["ssa"] = ssa.replay(work, build, pack, lock, inventory, units)
    report["bounds"], identities, local = projections(work, build, lock, spec["buffers"], report["ssa"])
    report["scc"] = scc(work, lock, identities, local)
    report["ir"] = whole.check_snapshot(work, snapshot, inventory)
    if any(p.read_bytes() != data for p, data in before.items()):
        raise ValueError("build or packs changed during replay")
    (work / "summary.json").write_text(json.dumps(report, indent=2) + "\n")
    return report


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--build-dir", required=True, type=Path)
    ap.add_argument("--work-dir", required=True, type=Path)
    ap.add_argument("--lock", type=Path)
    args = ap.parse_args()
    build, work = args.build_dir.resolve(), args.work_dir.resolve()
    if (work.is_relative_to(ROOT) and not work.is_relative_to(ROOT / ".klean/work")) or work.is_relative_to(build):
        ap.error("use a fresh report directory outside the build, external or under .klean/work")
    lock = args.lock.resolve() if args.lock else work / "replay.lock"
    report = run(build, work, lock, HERE / "packs/properties.toml", build / PIN["artifact"])
    print("LinkedBinaryClosed", report["LinkedBinaryClosed"])
    for name in ("flow", "assembly", "bounds"):
        print(name, report[name]["tiers"])
    for name, prop in report["ssa"].items():
        print(name, prop["tiers"])
    for name, prop in report["scc"]["properties"].items():
        print("SCC", name, prop["tiers"], "SCC only", len(prop["scc_only"]))
    print("Top ten read-only gaps", list(report["ssa"]["read_only"]["gaps"].items())[:10])


if __name__ == "__main__":
    main()
