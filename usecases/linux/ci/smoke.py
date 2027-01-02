"""Exercise declarative Linux fixtures using the generic extractor and solver."""

import argparse
from hashlib import sha1
import itertools
import json
import re
import shlex
from pathlib import Path
import subprocess
import sys
import tempfile
import tomllib
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
PACKAGE = HERE.parent
ROOT = PACKAGE.parents[1]
sys.path.insert(0, str(PACKAGE / "scripts"))
sys.path.insert(0, str(PACKAGE))
sys.path.insert(0, str(ROOT / "extractor" / "llvm"))
sys.path.insert(0, str(ROOT / "solver" / "flow"))

import compare
import dispatch
import verify
from cross_config import profiles
import extract as llvm_extract
import cache as flow_cache
import summary as flow_summary


def check_sequence(directory):
    root = directory / "fresh"
    profs = verify.PROFILES
    with patch.object(verify, "run") as run, patch.object(verify, "check_source"):
        builds = verify.build_profiles(root, profs, 2)
        for index, (name, build) in enumerate(zip(profs, builds, strict=True)):
            assert build == (root / "linux", root / "build", name)
            commands = [call.args for call in run.call_args_list]
            fetches = [cmd for cmd in commands if "fetch" in cmd]
            if index == 0:
                assert len(fetches) == 1 and fetches[0][-1] == verify.PIN["commit"]
            else:
                assert not fetches
            targets = [cmd[-1] for cmd in commands if cmd[0] == "make"]
            assert targets == (["mrproper"] if index else []) + [
                "tinyconfig", "olddefconfig", "bzImage"
            ]
            run.reset_mock()


def check_profiles(directory):
    header = directory / "include/generated/autoconf.h"
    header.parent.mkdir(parents=True)
    config = directory / ".config"
    for profile in compare.ORDER:
        options = {}
        for path in verify.profile_fragments(profile):
            options.update(verify.settings(path))
        if profile != "bpf-seccomp-net":
            options.pop("CONFIG_SECCOMP_FILTER", None)
        options.setdefault("CONFIG_BPF", "y")
        options.setdefault("CONFIG_NR_CPUS", "1" if options.get("CONFIG_SMP") == "n" else "2")
        options = {k: v for k, v in options.items() if v != "n"}
        config.write_text("".join(f"{k}={v}\n" for k, v in options.items()))
        header.write_text("".join(f"#define {k} {1 if v == 'y' else v}\n"
                                  for k, v in options.items()))
        assert verify.check_config(directory, profile)["profile"] == profile
        selected = profiles.selectors(options)
        assert isinstance(selected, dict)


def check_pillars(directory):
    directory.mkdir(parents=True, exist_ok=True)
    spec = tomllib.loads((HERE / "pillars.toml").read_text())

    def calls(fn):
        return [i for _, block in fn["blocks"] for i in block if i["op"] == "call"]

    for broken in (False, True):
        flags = ["-DBROKEN"] if broken else []
        cmd = ["clang", "-O1", *flags, "-c", str(HERE / "pillars.c")]
        obj = directory / "fixture.ko"
        subprocess.run([*cmd, "-o", obj], check=True)
        sections = subprocess.check_output(["readelf", "-SW", obj], text=True)
        assert ".init.text" in sections and ".exit.text" in sections
        text = subprocess.check_output([*cmd, "-S", "-emit-llvm", "-o", "-"], text=True)
        fns = {fn["name"]: fn for fn in llvm_extract.iter_functions(text)}
        module = spec["module"]
        init, exit_fn = (fns[n] for n in module["init_exit_pair"])
        register, = calls(init)
        assert register["callee"] == module["acquire"] and register["args"] == ["@device"]
        paired = [(c["callee"], c["args"]) for c in calls(exit_fn)] == [
            (module["release"], register["args"])]
        assert paired == (not broken)

        old, new = (fns[n] for n in spec["livepatch"]["pair"])
        assert (old["ptypes"], old["ret"]) == (new["ptypes"], new["ret"])
        same = llvm_extract.canon_fn(old) == llvm_extract.canon_fn(new)
        assert same == (not broken)

        kfunc = spec["kfunc"]
        take, drop = calls(fns[kfunc["caller"]])
        assert (take["callee"], drop["callee"]) == (kfunc["acquire"], kfunc["release"])
        assert (drop["args"] == [take["result"]]) == (not broken)


def compile_fixture(directory, source, flags=()):
    directory.mkdir(parents=True, exist_ok=True)
    command = ["clang", "-O1", *flags, "-c", str(source), "-o", "fixture.o"]
    (directory / "compile_commands.json").write_text(json.dumps([
        dict(directory=str(directory), file=str(source), command=shlex.join(command))]))
    work = directory / "ir"
    subprocess.run([str(ROOT / ".lake/build/bin/klean-extract"), "llvm", "--build-dir",
                    str(directory), "--work-dir", str(work), "--json",
                    str(directory / "extract.json")], check=True, capture_output=True, text=True)
    path, = work.glob("*.ll")
    return path, {fn["name"]: fn for fn in llvm_extract.iter_functions(path.read_text())}


def flow_obligation(fn, rules):
    return flow_summary.obligation(fn, flow_summary.project(fn, rules, set()))


def replay(proofs, expected=True):
    code = flow_cache.SCAN_HEADER + "".join(
        flow_summary.render_scan(i, proof) for i, proof in enumerate(proofs))
    if expected:
        flow_cache.run_lean(code, len(proofs), flow_cache.MEMORY_MIB)
    else:
        audited = flow_cache.AUDIT_IMPORT + code + flow_cache.AUDIT.format(len(proofs))
        result = subprocess.run(["lake", "env", "lean", "-j1",
                                 f"-M{flow_cache.MEMORY_MIB}", "--stdin"], cwd=ROOT,
                                input=audited, text=True, capture_output=True)
        assert result.returncode != 0 and "is false" in result.stdout, result.stdout + result.stderr


def check_handoff(directory, old, new, extensive):
    pack = PACKAGE / "module/interrupt.toml"

    def replay_pair(a, b, manifest, *options):
        return subprocess.run([str(ROOT / ".lake/build/bin/klean-solve"), "equiv",
                               str(a), str(b), "--pack", str(manifest), *options],
                              text=True, capture_output=True)

    # The last byte is pinned by a device write. A later read by the
    # same device aliases its IOVA but points beyond the retired range.
    region = directory / "region.toml"
    region.write_text('profile = "device"\nbase = 64\nsize = 8\nvectors = [2, 3]\n'
                      'trace = "events.json"\n')
    request = ["irqRaise", 7, 2]
    complete = ["dmaCompletion", 7, 9]
    outside = ["dmaRead", 7, 64, 72, 1]
    submission = ["dmaWrite", 7, 64, 71, 1]
    enter = [request, request, ["irqDeliver", 0, 2], ["irqRaise", 8, 3], ["irqDeliver", 0, 3]]
    leave = [["irqReturn", 0, 3], ["irqReturn", 0, 2]]
    store = ["memWrite", 0, "normal", 64, 1, 5, "none"]
    publish = ["fence", 0, "dmaWmb"]

    def replay_region(rows, manifest=pack):
        (directory / "events.json").write_text(json.dumps(rows))
        return replay_pair(old, new, manifest, "--retirement-pack", region)

    snapshot = directory / "snapshot.toml"
    snapshot.write_text(pack.read_text().replace('"safety.toml"', f'"{pack.parent / "safety.toml"}"')
                        .replace("[equiv]", "[equiv]\nsnapshot_vectors = [2]"))
    # A raise may precede publication. The matching delivery may not.
    overlap = [request, ["irqDeliver", 1, 2], *leave, ["irqReturn", 1, 2]]
    original = region.read_text()
    region.write_text(original + "readbacks = [[7, 48], [8, 56]]\n")
    post = ["mmioWrite", 1, 7, 40, 4, 1]
    flush = ["mmioRead", 0, 7, 48, 4, 0]
    other = ["mmioRead", 1, 8, 56, 4, 0]
    output = ["portOut", 1, 9, 1, 2]
    # Posting after the raise is allowed if the queue drains before delivery.
    result = replay_region([submission, complete, store, request, publish, output, post,
                            other, flush, *enter, outside, complete, *overlap, post, flush], snapshot)
    assert result.returncode == 0, result.stderr
    report = json.loads(result.stdout)
    retired = report["region_retirement"]
    assert retired["property"] == "quiet-vectors-and-drained-unpinned-region"
    assert retired["posted_queues"] == "drained-before-selected-deliveries-and-at-free"
    assert retired["snapshot_vectors"] == [2]
    assert retired["snapshot_property"] == "stable-from-delivery-until-matching-return"
    assert retired["vectors"] == [2, 3] and retired["coverage"] == "LocallyCertified"
    assert report["handoff"]["property"] == "drained-on-every-return"
    assert report["handoff"]["posted"] == "drained-on-every-return"
    assert report["handoff"]["readback"] == tomllib.loads(pack.read_text())["handoff"]["readback"]
    assert report["handoff"]["dispatch"] == "per-block-including-nested-handlers"
    assert report["coverage"] == dict(Extracted=1, LocallyCertified=1,
                                      ConditionallyMachineVerified=0, ClosedForProperty=0)
    # Both versions can be equally unsafe. Require rejection by Lean.
    mutations = ["BROKEN_HANDOFF", "BROKEN_LATE_WRITE"]
    if extensive:
        mutations.extend(["BROKEN_IRQ_BYPASS", "BROKEN_IRQ_REGISTER", "BROKEN_IRQ_REPOST"])
    for mutation in mutations:
        changed, _ = compile_fixture(directory / mutation, HERE / "safety.c", ["-D" + mutation])
        failed = replay_pair(changed, changed, pack)
        assert failed.returncode and "is false" in failed.stderr, failed.stderr
    if extensive:
        # Final drains cannot justify an earlier entry, including a nested one.
        for rows in ([post, other, *enter, *leave, flush],
                     [other, flush, *enter[:-1], post, enter[-1], flush, *leave],
                     [other, flush, *enter, *leave, post, publish],
                     [other, flush, output, flush],
                     [other, ["mmioRead", 0, 7, 49, 4, 0]]):
            failed = replay_region(rows)
            assert failed.returncode and "is false" in failed.stderr, (rows, failed.stderr)
        region.write_text(original)
        # All these executions are drained at free. The same projections
        # violate stability during service, including after a remote return.
        for rows in ([store, *enter, publish, *leave], [submission, *enter, complete, *leave],
                     [*enter, store, publish, *leave], [*enter, submission, complete, *leave],
                     [*enter, *overlap[:-1], store, publish, overlap[-1]]):
            failed = replay_region(rows, snapshot)
            assert failed.returncode and "is false" in failed.stderr, (rows, failed.stderr)
        legacy_region = replay_region([submission, complete, *enter, store, publish, *leave, outside])
        assert legacy_region.returncode == 0, legacy_region.stderr
        assert "snapshot_vectors" not in json.loads(legacy_region.stdout)["region_retirement"]
        # Each vector balances independently even when the stack order is wrong.
        for rows in ([*enter, request, *leave], [*enter, *reversed(leave)],
                     [submission, outside, complete], [submission, ["dmaCompletion", 8, 9]],
                     [*enter, store, ["fence", 0, "dmaRmb"], *leave]):
            failed = replay_region(rows)
            assert failed.returncode and "is false" in failed.stderr, (rows, failed.stderr)
        manifest = directory / "fence.toml"
        text = pack.read_text().replace('"safety.toml"', f'"{pack.parent / "safety.toml"}"')
        for tag in ("compilerBarrier", "mfence", "dmaRmb"):
            manifest.write_text(text.replace("dmaWmb", tag))
            failed = replay_pair(old, new, manifest)
            assert failed.returncode and "is false" in failed.stderr, failed.stderr
        manifest.write_text(text.replace("device", "x86Tso").replace("dmaWmb", "mfence"))
        result = replay_pair(old, new, manifest)
        assert result.returncode == 0, result.stderr
        manifest.write_text(text.replace('["readl", "@status"]', '["publish_completion"]'))
        conflict = replay_pair(old, new, manifest)
        assert conflict.returncode and "cannot also be a fence" in conflict.stderr
        manifest.write_text(text.split("readback =")[0])
        legacy = replay_pair(old, new, manifest)
        assert legacy.returncode == 0, legacy.stderr
        assert "posted" not in json.loads(legacy.stdout)["handoff"]


def check_safety(directory, extensive):
    spec = tomllib.loads((HERE / "pillars.toml").read_text())["safety"]
    rules = flow_summary.load_pack(HERE / spec["flow_pack"])
    path, fns = compile_fixture(directory / "safe", HERE / spec["source"])
    proofs = {}
    for name in spec["functions"]:
        status, proof = flow_obligation(fns[name], rules)
        assert status == "candidate", (name, status)
        proofs[name] = proof
    replay(list(proofs.values()))
    for mutation, name in spec["mutations"].items():
        _, broken = compile_fixture(directory / mutation, HERE / spec["source"],
                                    ["-D" + mutation])
        assert flow_obligation(broken[name], rules)[0] != "candidate", mutation
        if extensive:
            actions, _ = flow_summary.project(broken[name], rules, set())
            cfg = dict(proofs[name][0], actions=actions)
            replay([[cfg, *proofs[name][1:]]], expected=False)

    # Replay independently extracted worlds, including their teardown protocols.
    new, _ = compile_fixture(directory / "replacement", HERE / spec["source"], ["-fno-ident"])
    check_handoff(directory, path, new, extensive)
    command = [str(ROOT / ".lake/build/bin/klean-solve"), "equiv", str(path), str(new),
               "--pack", str(HERE / spec["relational_pack"])]
    result = subprocess.run(command, check=True, text=True, capture_output=True)
    report = json.loads(result.stdout)
    assert report["status"] == "proved" and report["flow_certificates"] == 6
    assert report["module_observation"] == "exact"
    assert report["module_contract"] == "conditional-on-old-contract-and-lifecycle"
    assert report["transition"] == "mixed-version-call-boundary"
    assert report["quiescence"] == "conditional-per-vector-and-device"
    assert report["reader_refinement"] == "conditional-on-old-shared-gate"
    assert report["mixed_reader_sources"] == ["proc", "timer"]
    assert report["interleaving"] == "per-instruction-shared-context"
    assert report["retirement"] == "conditional-on-old-implementation-and-trace"
    assert "initial queues and checked drain trace" in report["obligations"]
    assert report["posted_io"] == {side: ["write", "readback"] for side in ("old", "new")}
    assert "interleaved I/O binding through free" in report["obligations"]
    pair, selector, handler = report["pairs"]
    assert handler["repeatable"] and not handler["unprojected_calls"]
    assert report["reception"] == tomllib.loads(
        (HERE / spec["relational_pack"]).read_text())["reception"]
    assert report["reception_paths"] == "mixed-block-prefixes-and-returns"
    assert "fresh source, unique pending route at delivery and completion-to-request binding" in report["obligations"]
    assert "drained byte, no competing CPU or pinned DMA write" in report["obligations"]
    assert selector["old"] == selector["new"] == "configuration"
    assert pair["repeatable"] and not pair["unprojected_calls"]
    assert report["coverage"] == dict(Extracted=3, LocallyCertified=3,
                                      ConditionallyMachineVerified=0, ClosedForProperty=0)
    manifest_data = tomllib.loads((HERE / spec["relational_pack"]).read_text())
    assert report["cutover"] == dict(manifest_data["cutover"],
                                      property="conditional-replacement-only-suffix")
    assert "all dispatch CPUs covered and acknowledgements persistent" in report["obligations"]
    assert report["publication"] == manifest_data["publication"]
    assert report["publication_fields"] == len(manifest_data["publication"]["writes"])
    assert report["quiescence_script"] == manifest_data["equiv"]["quiescence"]
    assert "same execution prefix through free for all three projections" in report["obligations"]
    assert "device frame and unchanged descriptor until DMA read" in report["obligations"]
    assert report["publication_paths"] == "mixed-block-prefixes-and-returns"
    for world in ("old", "new"):
        result = report["protocol"][world]
        assert set(result["readers"]) == {"proc", "timer"}
        assert result["binary_operations"]["replacement_locked"] == 1
        assert result["block_bounds"]["callback"] == 1
        assert result["block_bounds"]["replacement_locked"] > 1
        assert result["effects"]["teardown"][-1] == "rel:allocation"
    changes = ["BROKEN_RESULT", "BROKEN_PATCH_LEAK", "BROKEN_DRAIN"]
    if extensive:
        changes.extend(["BROKEN_PATCH_OBJECT", "CONFIG_SMP", "BROKEN_ORDER"])
        changes.extend(["BROKEN_READBACK", "BROKEN_REPOST", "BROKEN_REGISTER"])
    for mutation in changes:
        changed, mutated = compile_fixture(directory / mutation, HERE / spec["source"],
                                           ["-D" + mutation])
        if mutation == "BROKEN_PATCH_OBJECT":
            # Resource kinds still balance. The paired call operands must differ.
            assert flow_obligation(mutated[pair["new"]], rules)[0] == "candidate"
        failed = subprocess.run([*command[:3], str(changed), *command[4:]],
                                text=True, capture_output=True)
        assert failed.returncode != 0, mutation
        if mutation in ("BROKEN_READBACK", "BROKEN_REPOST"):
            assert "is false" in failed.stderr, failed.stderr
        if mutation == "BROKEN_REGISTER":
            assert "unmatched posted_io arguments" in failed.stderr, failed.stderr
        if mutation in ("BROKEN_DRAIN", "BROKEN_ORDER"):
            assert "teardown: Flow missing-required" in failed.stderr, failed.stderr

    if extensive:
        # Equal versions can both be unsafe. Keep the two bodies identical
        # so structural equivalence cannot account for a rejection.
        for mutation in ("BROKEN_PUBLICATION", "BROKEN_REWRITE", "BROKEN_DOORBELL",
                         "BROKEN_FIELD", "BROKEN_SECOND_BARRIER",
                         "BROKEN_DIRECTION", "BROKEN_RESPONSE", "BROKEN_LATE_BARRIER"):
            changed, _ = compile_fixture(directory / mutation, HERE / spec["source"],
                                         ["-D" + mutation])
            failed = subprocess.run([*command[:2], str(changed), str(changed), *command[4:]],
                                    text=True, capture_output=True)
            assert failed.returncode and "is false" in failed.stderr, (mutation, failed.stderr)

    # The two packs must agree on effects of a shared callback, even if
    # both independently balance the same acquisition and release.
    alternate = directory / "alternate.toml"
    alternate.write_text((HERE / spec["flow_pack"]).read_text().replace('"raw"', '"other"'))
    manifest = directory / "conflict.toml"
    relational = (HERE / spec["relational_pack"]).resolve()
    transition = relational.parent / tomllib.loads(relational.read_text())["equiv"]["protocol_pack"]
    manifest.write_text('[equiv]\npairs = [["previous_locked", "replacement_locked"]]\n'
                        f'flow_pack = "alternate.toml"\nprotocol_pack = "{transition}"\n')
    conflict = subprocess.run([*command[:-1], str(manifest)], text=True, capture_output=True)
    assert conflict.returncode != 0 and "inconsistent Flow contract" in conflict.stderr

    # Independently valid resource interfaces must agree across the transition.
    flow = directory / "different-flow.toml"
    flow.write_text('[calls._raw_spin_lock]\nacquire = "raw"\n'
                    '[calls._raw_spin_unlock]\nrelease = "raw"\n'
                    '[functions.previous_locked]\nentry = ["ambient"]\nexit = ["ambient"]\n')
    pair = directory / "different-pair.toml"
    pair.write_text('[equiv]\npairs = [["previous_locked", "replacement_locked"]]\n'
                    'flow_pack = "different-flow.toml"\n')
    failed = subprocess.run([*command[:-1], str(pair)], text=True, capture_output=True)
    assert failed.returncode != 0 and "Flow boundary mismatch" in failed.stderr

    if extensive:
        check_layout(directory, command[:2], pair)
        check_reception(directory, command[:2], manifest_data["reception"])
        check_operands(directory, command)
        check_cutover(directory, command, manifest_data["cutover"])


def check_cutover(directory, command, spec):
    manifest = directory / "cutover.toml"
    flow = PACKAGE / "module/safety.toml"
    events = spec["events"]
    # An acknowledgement inside a handler, even after a drain, cannot
    # stand for the interrupted normal path. A later valid one cannot fix it.
    fence, ack = events[-2:]
    assert fence[0] == "fence" and ack[0] == "ack"
    resume = next(i for i, row in enumerate(events) if row[:2] == ["irqReturn", ack[1]])
    nested = events[:resume] + [fence, ack] + events[resume:]
    inbound = events[:-2] + [["fence", fence[1], "dmaRmb"], ack]
    for rows in (nested, inbound, events[:-1]):
        manifest.write_text('[equiv]\npairs = [["configuration", "configuration"]]\n'
                            f'flow_pack = "{flow}"\n[cutover]\n'
                            f'profile = "{spec["profile"]}"\ncpus = {spec["cpus"]}\n'
                            f'ack = "{spec["ack"]}"\nevents = {json.dumps(rows)}\n')
        failed = subprocess.run([*command[:-1], str(manifest)], text=True, capture_output=True)
        assert failed.returncode and "is false" in failed.stderr, failed.stderr




def check_operands(directory, command):
    # Keep the original pack, including all interrupt and device evidence.
    # Clang normally puts the literal last, so vary the IR after extraction.
    source = Path(command[3]).read_text()
    changed = directory / "operands.ll"
    swapped, count = re.subn(r"( = add i32 )(%[a-zA-Z0-9._]+), 1\b", r"\g<1>1, \2", source)
    assert count
    changed.write_text(swapped)
    args = [*command[:3], str(changed), *command[4:]]
    result = subprocess.run(args, text=True, capture_output=True)
    assert result.returncode == 0, result.stderr
    report = json.loads(result.stdout)
    assert report["module_observation"] == "ordered-symmetric-operands"
    assert [p["alignment"] for p in report["pairs"]] == ["commutative", "exact", "exact"]
    assert report["coverage"]["ConditionallyMachineVerified"] == 0
    assert report["coverage"]["ClosedForProperty"] == 0
    changed.write_text(swapped.replace(" = add i32 1,", " = add nsw i32 1,"))
    failed = subprocess.run(args, text=True, capture_output=True)
    assert failed.returncode and "equivalence unproved" in failed.stderr



def check_reception(directory, command, rules):
    pack = directory / "receive.toml"
    flow = PACKAGE / "module/safety.toml"
    pack.write_text(f'[equiv]\nflow_pack = "{flow}"\n[reception]\n' +
                    "".join(f"{k} = {json.dumps(v)}\n" for k, v in rules.items()))
    before, after = directory / "rx-old.ll", directory / "rx-new.ll"
    args = [*command, before, after, "--pack", pack, "--fn", "receive"]
    entry = ("@response = external global i8\n@lock = external global i32\n"
             "declare void @_raw_spin_lock(ptr)\ndeclare void @_raw_spin_unlock(ptr)\n"
             "declare void @dma_rmb()\ndeclare i8 @load_byte(ptr)\n"
             "define i32 @receive(i1 %again) {\nentry:\n"
             "  call void @_raw_spin_lock(ptr @lock)\n  br label %order\n")
    order = "order:\n  call void @dma_rmb()\n  br label %consume\n"
    load = ("consume:\n  %v = call i8 @load_byte(ptr @response)\n"
            "  br i1 %again, label %order, label %done\n")
    done = "done:\n  call void @_raw_spin_unlock(ptr @lock)\n  ret i32 0\n}\n"
    before.write_text(entry + order + load + done)
    after.write_text(entry + load + order + done)
    result = subprocess.run(args, text=True, capture_output=True)
    assert not result.returncode, result.stderr
    # A back edge cannot reuse a barrier. A disconnected read cannot
    # witness a handler that returns immediately in both versions.
    for body in (entry + order + load.replace("%order", "%consume") + done,
                 entry.replace("%order", "%done") + order + load + done):
        before.write_text(body)
        after.write_text(body)
        failed = subprocess.run(args, text=True, capture_output=True)
        assert failed.returncode and "is false" in failed.stderr, failed.stderr


def check_layout(directory, command, pack):
    # Keep the branch and labels fixed while changing the layout in the IR.
    entry = "define i32 @choose(i1 %x) {\nentry:\n  br i1 %x, label %yes, label %no\n"
    yes = "yes:\n  ret i32 1\n"
    no = "no:\n  ret i32 0\n"
    before, after = directory / "before.ll", directory / "after.ll"
    args = [*command, str(before), str(after), "--fn", "choose", "--pack", str(pack)]
    before.write_text(entry + yes + no + "}\n")
    after.write_text(entry + no + yes + "}\n")
    result = subprocess.run(args, text=True, capture_output=True)
    assert result.returncode == 0, result.stderr
    assert json.loads(result.stdout)["pairs"][0]["reordered"]
    after.write_text(entry + no + yes.replace("i32 1", "i32 2") + "}\n")
    changed = subprocess.run(args, text=True, capture_output=True)
    assert changed.returncode != 0 and "equivalence unproved" in changed.stderr
    # Replay starts at the first block, whatever its label. A failed entry
    # lookup on both sides would accept the changed return value.
    start = entry.replace("entry:", "start:")
    before.write_text(start + yes + no + "}\n")
    after.write_text(start + no + yes + "}\n")
    renamed = subprocess.run(args, text=True, capture_output=True)
    assert renamed.returncode == 0, renamed.stderr
    after.write_text(start + no + yes.replace("i32 1", "i32 2") + "}\n")
    renamed = subprocess.run(args, text=True, capture_output=True)
    assert renamed.returncode != 0 and "equivalence unproved" in renamed.stderr, renamed.stderr


def check_dispatch(directory):
    def selector(name, expr, ty="i8"):
        return f"""define i32 @{name}({ty} %x, {ty} %y, ptr %p) {{
entry:
  %v = load {ty}, ptr %p
  %key = {expr}
  switch {ty} %key, label %other [{ty} 0, label %zero]
zero:
  ret i32 1
other:
  ret i32 0
}}
"""

    # Only the selector that depends on the load needs a load contract.
    ir = (selector("quot", "udiv i8 %x, 8") + selector("rem", "urem i8 %x, -1") +
          selector("bit", "udiv i1 %x, true", "i1") + selector("loaded", "urem i8 %v, 8"))
    rejected = ("udiv i8 %x, 0", "urem i8 %x, 256", "udiv i8 %x, %y",
                "udiv exact i8 %x, 8", "urem i8 %x, undef", "udiv i8 poison, 8")
    ir += "".join(selector(f"reject{i}", expr) for i, expr in enumerate(rejected))
    hashes = {fn["name"] + "@selectors.ll": sha1(llvm_extract.canon_fn(fn).encode()).hexdigest()[:16]
              for fn in llvm_extract.iter_functions(ir)}
    (directory / "ir").mkdir(parents=True)
    (directory / "ir" / "selectors.ll").write_text(ir)
    pack = directory / "rules.toml"
    pack.touch()
    report = dispatch.replay(directory, None, pack, directory / "lock", {"function_hashes": hashes},
                             {"selectors.ll": {}})
    assert report["with_dispatch"] == 4 + len(rejected)
    rows = (directory / "dispatch.jsonl").read_text().splitlines()
    assert {r["name"]: r["residual"] for r in map(json.loads, rows)} == {
        "quot": [], "rem": [], "bit": [], "loaded": ["softwareContract"]}


def check_flow_matrix(directory):
    spec = tomllib.loads((HERE / "pillars.toml").read_text())["cross_config"]
    rules = flow_summary.load_pack(HERE / spec["flow_pack"])
    proofs = []
    observations = set()
    for bits in itertools.product((False, True), repeat=len(spec["selectors"])):
        settings = dict(zip(spec["selectors"], bits, strict=True))
        flags = ["-D" + key for key, enabled in settings.items() if enabled]
        _, fns = compile_fixture(directory / str(len(observations)), HERE / spec["source"], flags)
        status, proof = flow_obligation(fns[spec["function"]], rules)
        assert (status == "candidate") == settings[spec["safe_when"]], (settings, status)
        if proof:
            proofs.append(proof)
        observation = fns[spec["observation"]]
        insns = [ins for _, block in observation["blocks"] for ins in block]
        assert len(insns) == 1 and insns[0]["op"] == "ret"
        value = int(insns[0]["v"])
        assert value == sum(int(bit) << (len(bits) - i - 1) for i, bit in enumerate(bits))
        observations.add(value)
    assert len(observations) == 2 ** len(spec["selectors"])
    replay(proofs)


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--lean", action="store_true", help="Also replay invalid resource certificates and require rejection")
    args = ap.parse_args(argv)
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        check_sequence(root / "seq")
        check_profiles(root / "prof")
        check_pillars(root / "pillars")
        check_safety(root / "safety", args.lean)
        check_dispatch(root / "dispatch")
        check_flow_matrix(root / "matrix")
    print("linux declarative smoke ok")


if __name__ == "__main__":
    main()
