"""Rebuild and replay the cyclic call proofs against the input IR."""
from hashlib import sha1, sha256
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path[:0] = [str(ROOT / "usecases/linux/scripts"), str(ROOT / "solver/flow")]
import callees
import forward
import reduced_product as rp
import ssa
from cycles import candidate


def function(ir, unit, name, plan):
    text = (ir / unit).read_text()
    linkage = callees.linkage(text)[name]
    assert linkage != "weak"
    functions = rp.extract.iter_functions(text, expand_addresses=plan.get("explicitAddresses", False))
    fn = next(v for v in functions if v["name"] == name)
    if plan.get("byteLoops"):
        fn = rp.byte_loops(fn)
    code = rp.declaration(fn).removesuffix("\n")
    assert not rp.extract.has_extram(code) and not rp.extract.unresolved(code)
    key = sha1(rp.extract.canon_fn(fn).encode()).hexdigest()[:16]
    return fn, code, dict(unit=unit, name=name, ir_hash=key, linkage=linkage,
                          ssa_sha256=sha256(code.encode()).hexdigest())


def bindings(ir, build):
    # Flat names in the Linux subset are relative to source/build.
    entries = callees.linked_units(build)
    linked = {"linux/" + src.split("/kernel/linux/")[-1].split("/kernel/build-minimal/")[-1]
              .replace("/", "_") + ".ll" for src in entries}
    providers = {}
    for unit, path in rp.cache.inputs(ir / "linux", None):
        key = "linux/" + unit
        if key in linked:
            for name, kind in callees.linkage(path.read_text()).items():
                if kind == "strong":
                    providers.setdefault(name, []).append(key)
    return linked, providers


def pair(ir, bindings, fixture):
    linked, providers = bindings
    unit, name, form, targets, sample = fixture
    fn, src, caller = function(ir, unit, name, {form: True} if form else {})
    exclude = rp.extract.repeated_returns((ir / unit).read_text())
    item = candidate(unit, fn, exclude, form, 0) or candidate(unit, fn, exclude, form, 0, offset=True)
    assert item[0] == src
    plan = item[1]["plans"]["CallerBound"]
    assert not plan.get("returning") and callees.step_calls(fn) is None
    f = "fn_" + rp.extract.lean_symbol(name)
    code = forward.HEADER + src + "\n"
    code += (ssa.offset_certificate(0, f, plan, caller=True) if "flow" in plan
             else forward.statement(0, f, "CallerBound", plan))
    bodies, symbols, costs, proofs = {}, [], [], []
    for target in targets:
        leaf, dst, identity = function(ir, *target, {})
        if unit != identity["unit"]:
            assert identity["linkage"] == "strong"
            assert {unit, identity["unit"]} <= linked
            identity["strongProviders"] = providers[identity["name"]]
            assert identity["strongProviders"] == [identity["unit"]]
        blocks = dict(leaf["blocks"])
        graph = {l: forward.edges(b[-1]) for l, b in blocks.items()}
        entry = forward.linear_bound(leaf, blocks, graph, acyclic=True)
        costs.append(entry["limit"])
        symbols.append("fn_" + rp.extract.lean_symbol(leaf["name"]))
        proofs.append("(Solver.Certificate.InductiveBound.Linear.directEntry "
                      f"(a := {entry['rows']}) (by decide +kernel))")
        code += dst + "\n"
        bodies[leaf["name"]] = dict(identity, returnType=leaf["ret"], plan=entry)

    graph = {l: forward.edges(b[-1]) for l, b in fn["blocks"]}
    cyclic = set().union(*forward.cycles(graph))
    sites = []
    for label, body in fn["blocks"]:
        for i, ins in enumerate(body):
            if ins["op"] != "call" or "checked" in ins or forward.intrinsic(ins):
                continue
            target = bodies[ins["callee"]]
            if ins.get("result"):
                assert ins.get("ret_ty") == target["returnType"]
            sites.append(dict(label=label, index=i, cyclic=label in cyclic, target=target["name"],
                              result=ins.get("result"), arguments=ins["args"],
                              transport=ins.get("ret_ty") if ins.get("result") else "discard word"))
    assert any(s["cyclic"] and s["target"] == targets[0][1] for s in sites)
    assert {s["target"] for s in sites} == bodies.keys()
    limit = plan["limit"] * (max(costs) + 2)
    ns = "Solver.Certificate.LoopBound.Direct"
    params = f"(cost := {costs[0]})"
    if len(costs) == 2:
        ns += ".Pair"
        params = f"(u := {costs[0]}) (v := {costs[1]})"
    checks = "(by decide +kernel) " * (1 + len(costs))
    code += (f"theorem cert_1 : {ns}.Verified {f} {' '.join(symbols)} {limit} := "
             f"{ns}.verified {params} cert_0 {checks}{' '.join(proofs)}\n")
    witness = None
    if sample:
        label, seed, args, load, steps, word = sample
        site = next(s for s in sites if s["label"] == label and s["target"] == targets[0][1])
        assert site["cyclic"]
        result = site["result"]
        dest = f'(some "{result[1:]}")' if result else "none"
        cut = f'(Sample.site {f} "{label}" "{targets[0][1]}" {seed})'
        term = f"{symbols[0]} {cut} {args} {load} {steps} {word} {dest}"
        code += (HERE / "Trace.lean").read_text().split("\n", 1)[1]
        code += f"\ntheorem cert_2 : Sample.Played {term} := Sample.played (by decide +kernel)\n"
        witness = dict(start="cyclic call site", label=label, registerSeed=seed,
                       calleeArgs=args, loadReply=load, calleeSteps=steps, returnedWord=word,
                       destination=result, resumedSteps=1, total=steps+3)
    count = 2 + int(bool(sample))
    if name in STARTS:
        load_reply = load
        inputs, load, before = STARTS[name]
        reached = f'(Sample.reached {f} {inputs} {load} {before} "{label}")'
        code += (f"theorem cert_3 : Sample.Played {term.replace(cut, reached)} := "
                 "Sample.played (by decide +kernel)\n")
        length = before + steps + 3
        code += f"""
theorem cert_4 : ∃ x, Klean.Llvm.Effect.enter {f} {inputs} Sample.base = some x ∧
    Solver.Certificate.LoopBound.Direct.Prefix {symbols[0]} x {length} ∧ {length} ≤ {limit} := by
  obtain ⟨x, enter, prefixPath⟩ := Sample.fromEntry (caller := {f}) (leaf := {symbols[0]})
    (inputs := {inputs}) (load := {load}) (n := {before}) (label := "{label}")
    (args := {args}) (v := {load_reply}) (m := {steps}) (w := {word}) (dst := {dest})
    (by decide +kernel)
  obtain ⟨y, eq, bound⟩ := cert_1.2.2.2 {inputs} Sample.base
  cases Option.some.inj (enter.symm.trans eq)
  exact ⟨x, enter, prefixPath, bound _ prefixPath⟩
"""
        witness["fromEntry"] = dict(inputs=inputs, loadReply=load, beforeCall=before, total=length)
        count += 2
    rp.cache.run_lean(code, count, 4096)
    return dict(caller=caller, targets=list(bodies.values()), sites=sites, callerPlan=plan,
                limit=limit, witness=witness, lean=code, certificates=count, replay="passed")


def main(ir, build):
    index = bindings(ir, build)
    results = []
    for fixture in CASES:
        print(fixture[1], flush=True)
        results.append(pair(ir, index, fixture))
    assert sum(bool(r["witness"]) for r in results) >= 15
    (HERE / "pairs.json").write_text(json.dumps(results, indent=2) + "\n")


STARTS = {
    "tty_value_to_baud": ([8], 0, 5),
    "prandom_bytes_state": ([1 << 64, 1 << 64, 8], 0, 4),
}

CASES = [
    ('busybox/libbb_process_escape_sequence.c.ll', 'strcpy_and_process_escape_sequences', 'explicitAddresses',
     [('busybox/libbb_process_escape_sequence.c.ll', 'bb_process_escape_sequence')],
     None),
    ('busybox/libbb_speed_table.c.ll', 'tty_value_to_baud', None,
     [('busybox/libbb_speed_table.c.ll', 'tty_baud_to_value')],
     ('do.body', 18446744073709551616, [0], 0, 14, 0)),
    ('linux/arch_x86_events_intel_ds.c.ll', 'intel_pmu_pebs_late_setup', None,
     [('linux/arch_x86_events_core.c.ll', 'is_x86_event')],
     None),
    ('linux/arch_x86_lib_insn.c.ll', 'insn_get_prefixes', None,
     [('linux/arch_x86_lib_inat.c.ll', 'inat_get_opcode_attribute')],
     ('99', 18446744073709551616, [0], 0, 4, 0)),
    ('linux/drivers_cpufreq_freq_table.c.ll', 'cpufreq_frequency_table_cpuinfo', None,
     [('linux/drivers_cpufreq_cpufreq.c.ll', 'cpufreq_boost_enabled')],
     None),
    ('linux/drivers_tty_vt_vt.c.ll', 'vc_uniscr_copy_line', 'byteLoops',
     [('linux/drivers_tty_vt_consolemap.c.ll', 'inverse_translate')],
     ('46', 18446744073709551616, [18446744073709551616, 0, 0], 0, 9, 0)),
    ('linux/fs_filesystems.c.ll', 'find_filesystem', None,
     [('linux/lib_string.c.ll', 'strncmp')],
     ('10', 18446744073709551616, [18446744073709551616, 18446744073709551616, 0], 0, 4, 0)),
    ('linux/fs_proc_generic.c.ll', 'pde_subdir_find', None,
     [('linux/lib_string.c.ll', 'memcmp')],
     ('17', 18446744073709551616, [18446744073709551616, 18446744073709551616, 0], 0, 9, 0)),
    ('linux/fs_proc_generic.c.ll', 'pde_subdir_after', None,
     [('linux/lib_string.c.ll', 'memcmp')],
     ('18', 18446744073709551616, [18446744073709551616, 18446744073709551616, 0], 0, 9, 0)),
    ('linux/kernel_bpf_bpf_lru_list.c.ll', '__bpf_lru_list_rotate', None,
     [('linux/kernel_bpf_bpf_lru_list.c.ll', '__bpf_lru_node_move')],
     ('17', 18446744073709551616, [18446744073709551616, 18446744073709551616, 0], 255, 5, 0)),
    ('linux/kernel_bpf_equation_join.c.ll', 'find_sum_part', None,
     [('linux/kernel_bpf_equation_join.c.ll', 'translate_expr')],
     ('60', 18446744073709551616, [18446744073709551616, 0, 18446744073709551616], 0, 5, 1)),
    ('linux/kernel_bpf_fixups.c.ll', 'bpf_mark_may_goto_nops', None,
     [('linux/kernel_bpf_verifier.c.ll', 'bpf_is_may_goto_insn')],
     ('45', 18446744073709551616, [18446744073709551616], 0, 5, 0)),
    ('linux/kernel_bpf_flow.c.ll', 'bpf_flow_drop_guards', None,
     [('linux/kernel_bpf_loops.c.ll', 'bpf_loop_at_index')],
     None),
    ('linux/kernel_bpf_pads.c.ll', 'bpf_pads_conflict', None,
     [('linux/kernel_bpf_pads.c.ll', 'bpf_pad_must_unwind')],
     ('15', 18446744073709551616, [18446744073709551616, 18446744073709551616], 0, 11, 1)),
    ('linux/kernel_bpf_trampoline.c.ll', 'init_trampolines', 'byteLoops',
     [('linux/kernel_locking_mutex.c.ll', 'mutex_init_generic')],
     ('1', 18446744073709551616, [18446744073709551616], 0, 8, 0)),
    ('linux/lib_maple_tree.c.ll', 'mas_wr_store_type', None,
     [('linux/lib_maple_tree.c.ll', 'mas_wr_walk_descend')],
     None),
    ('linux/lib_maple_tree.c.ll', 'mas_wr_walk_index', None,
     [('linux/lib_maple_tree.c.ll', 'mas_wr_walk_descend')],
     None),
    ('linux/lib_random32.c.ll', 'prandom_bytes_state', None,
     [('linux/lib_random32.c.ll', 'prandom_u32_state')],
     ('5', 18446744073709551616, [18446744073709551616], 0, 38, 0)),
    ('linux/lib_uuid.c.ll', '__uuid_parse', None,
     [('linux/lib_hexdump.c.ll', 'hex_to_bin')],
     ('26', 18446744073709551616, [0], 0, 18, 4294967295)),
    ('linux/mm_memblock.c.ll', '__next_mem_range_rev', None,
     [('linux/mm_memblock.c.ll', 'should_skip_region')],
     ('32', 18446744073709551616, [18446744073709551616, 18446744073709551616, 0], 0, 5, 0)),
    ('linux/fs_xattr.c.ll', 'xattr_supports_user_prefix', None,
     [('linux/lib_string.c.ll', 'strncmp'), ('linux/fs_bad_inode.c.ll', 'is_bad_inode')],
     ('26', 18446744073709551616, [18446744073709551616, 18446744073709551616, 0], 0, 4, 0)),
]


if __name__ == "__main__":
    main(*map(Path, sys.argv[1:]))
