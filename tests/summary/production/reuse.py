"""Exercise the production sweep entry point on a slice of the real inventory."""
from hashlib import sha1, sha256
import json
import re
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path[:0] = [str(ROOT / "usecases/linux/scripts"), str(ROOT / "solver/flow")]
import sweep
import ssa
import dispatch
import reduced_product as rp

UNITS = {
    "mm_early_ioremap.c.ll": "early_ioremap_setup",
    "kernel_sched_build_utility.c.ll": "wait_bit_init",
    "arch_x86_boot_compressed_misc.c.ll": "xz_crc32_init",
}


def check_unit(path, name):
    text = path.read_text()
    fn = next(fn for fn in rp.extract.iter_functions(text) if fn["name"] == name)
    unit = path.name
    digest = sha1(rp.extract.canon_fn(fn).encode()).hexdigest()[:16]
    inventory = dict(function_hashes={name + "@" + unit: digest}, functions_extracted=1)
    computed, consumers, replays = [], {}, []
    infer, candidate, store = rp.infer, dispatch.candidate, rp.store_plan
    loop, check = ssa.loop_step_plan, rp.cache.run_lean

    def inference(*args, **kwargs):
        cuts = infer(*args, **kwargs)
        computed.append(cuts)
        return cuts

    def selectors(unit, fn, twice, product):
        result = candidate(unit, fn, twice, product)
        consumers["dispatch.selectors"] = product, product.cuts, result[1]["cuts"]
        return result

    def stores(fn, product):
        result = store(fn, product)
        consumers["ssa.stores"] = product, product.cuts, result["cuts"]
        return result

    def step_plan(fn, product):
        result = loop(fn, product)
        consumers["ssa.steps"] = product, product.step_cuts, result["rows"]
        return result

    def audit(code, count, memory, libs=()):
        assert memory == 4096
        check(code, count, memory, libs)
        replays.append(dict(lean=code, certificates=count, result="passed"))

    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        (work / "ir").mkdir()
        # Retain the exact module layout, attributes, types and selected
        # definition. The inventory deliberately has one function per run.
        source = re.sub(r"^define [^\n]*?@([\w.$-]+)\(.*?^\}", lambda m:
                        m[0] if m[1] == name else "", text, flags=re.M | re.S)
        (work / "ir" / unit).write_text(source)
        with (patch.object(rp.cache, "MEMORY_MIB", 4096),
              patch.object(rp, "infer", inference),
              patch.object(dispatch, "candidate", selectors),
              patch.object(rp, "store_plan", stores),
              patch.object(ssa, "loop_step_plan", step_plan),
              patch.object(rp.cache, "run_lean", audit)):
            selectors_report, properties = sweep.replay_ssa(
                work, None, ROOT / "tests/extractor/preempt.toml", work / "lock", inventory, {unit: {}})
        summary = {"dispatch.selectors": selectors_report,
                   "ssa.stores": properties["defined_stores"]["reduced_product"],
                   "ssa.steps": properties["step_bounds"]["loops"]}
        assert all(v["tiers"]["ClosedForProperty"] == 1 for v in summary.values())
        step = json.loads((work / "loop-step-bounds.jsonl").read_text())
        assert step["ranking"] == "ascending"
        for receipt in ("dispatch", "reduced-stores"):
            assert json.loads((work / (receipt + ".jsonl")).read_text())["cuts"] == rp.certificate(computed[0])

    assert len(computed) == 1 and len(replays) == 2
    product, cuts, encoded = consumers["dispatch.selectors"]
    assert consumers["ssa.stores"][2] is encoded
    assert cuts is computed[0] and cuts is product.step_cuts
    assert all(other is product and env is cuts for other, env, _ in consumers.values())
    assert consumers["ssa.steps"][2] == step["rows"]
    table = []
    for (pred, label), env in sorted(cuts.items()):
        cut = rp.cutpoint(pred, label, env)
        for _, _, proof in consumers.values():
            assert cut in proof
        table.append(dict(pred=pred, label=label, cut=cut,
                          id=sha256(cut.encode()).hexdigest(),
                          intervals={k: vars(v) for k, v in sorted(env.items())}))
    assert any(c["intervals"] for c in table)
    # Retain only the first back-edge value while retaining the same CFG.
    # Each checker must independently reject the narrowed environment.
    bad = dict(cuts)
    edge, = [k for k in bad if k[0] == k[1]]
    key, = bad[edge]
    span = bad[edge][key]
    bad[edge] = {key: rp.Span(span.lo, span.lo)}
    before, after = (rp.cutpoint(*edge, env[edge]) for env in (cuts, bad))
    invalid = rp.certificate(bad)
    assert invalid == encoded.replace(before, after) and invalid != encoded
    f = "fn_" + rp.extract.lean_symbol(name)
    negative = ssa.forward.HEADER + rp.declaration(fn) + "open Klean.Llvm.Reduced\n"
    negative += (f"theorem cert_0 : check {f} {invalid} = false ∧ "
                 f"checkPlan {f} (storePlan {invalid}) = false")
    rejected = ["dispatch.selectors", "ssa.stores"]
    rows = step["rows"].replace(before, after)
    assert rows != step["rows"]
    negative += f" ∧ Solver.Certificate.InductiveBound.check {f} {rows} {step['limit']} = false"
    rejected.append("ssa.steps")
    negative += " := by decide +kernel\n"
    check(negative, 1, 4096)
    return dict(unit="linux/" + unit, name=name, ir_hash=digest, inferences=len(computed),
                sameProduct=True, sameCutMap=True, identicalSelectorStoreEncoding=True,
                invariant=sha256(encoded.encode()).hexdigest(), cuts=table,
                consumers=list(consumers), sweep=summary, step=step, replay=replays,
                mutation=dict(cut=after, rejected=rejected, lean=negative, replay="passed"),
                residual=dict(selectors="selector definedness", stores="store payload definedness",
                              steps="singleton interval bands and edge credits"))


if __name__ == "__main__":
    rows = []
    for unit, name in UNITS.items():
        print(name, flush=True)
        rows.append(check_unit(Path(sys.argv[1]) / "linux" / unit, name))
    (HERE / "reuse.json").write_text(json.dumps(rows, indent=2) + "\n")
