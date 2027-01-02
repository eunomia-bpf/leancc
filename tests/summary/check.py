"""Adversarial replay on the same emitted SSA as the forward solver."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "solver/flow"))
import forward
import reduced_product as rp
import ashr
import exact_shifts
import addition
import bitwise
import extrema
import equality_guard
import exact_division
import funnel
import funnel_multiple
import variable_funnel
import leading_zeros
import modular_product
import guard_bounds
import switch_bounds
import signed_guard
import population
import signed_remainder
import constant_quotient
import signed_product
import signed_shift
import reversal
import subtraction
import truncation
import trailing_zeros
import unsigned_saturation
import signed_saturation
import scaling
import overflow_pair
import ashr_negative_i16
import bswap_divisor_i16
import bswap_word
import exact_zero_i16
import freeze_count
import leading_shift_i32
import logical_count
import negative_max
import population_divisor
import population_high_byte
import quotient
import remainder_boundary
import remainder_identity_i16
import saturation_ceiling
import select_poison
import sign_crossing
import sign_extension
import signed_division
import trailing_zero_poison
import truncation_i16
import unsigned_residue
import usub_zero
import zero_extension

# Every standalone regression driver in this directory, by module name.
# `check.py` itself and `compare.py` (a non-regression report utility with
# no main() suite) are the only files excluded; an unregistered driver or a
# registered one dropped from __main__ fails the inventory check below.
DRIVERS = (
    "ashr", "exact_shifts", "addition", "bitwise", "extrema",
    "equality_guard", "exact_division", "funnel", "funnel_multiple",
    "variable_funnel", "leading_zeros", "modular_product", "guard_bounds",
    "switch_bounds", "signed_guard", "population", "signed_remainder",
    "constant_quotient", "signed_product", "signed_shift", "reversal",
    "subtraction", "truncation", "trailing_zeros", "unsigned_saturation",
    "signed_saturation", "scaling", "overflow_pair", "ashr_negative_i16",
    "bswap_divisor_i16", "bswap_word", "exact_zero_i16", "freeze_count",
    "leading_shift_i32", "logical_count", "negative_max",
    "population_divisor", "population_high_byte", "quotient",
    "remainder_boundary", "remainder_identity_i16", "saturation_ceiling",
    "select_poison", "sign_crossing", "sign_extension", "signed_division",
    "trailing_zero_poison", "truncation_i16", "unsigned_residue",
    "usub_zero", "zero_extension",
)


def _check_inventory():
    found = {
        path.stem
        for path in HERE.glob("*.py")
        if path.stem not in ("check", "compare")
        and "def main(" in path.read_text()
    }
    assert found == set(DRIVERS), (
        f"summary driver inventory mismatch: unregistered={sorted(found - set(DRIVERS))} "
        f"dropped={sorted(set(DRIVERS) - found)}")


def loop_bounds():
    text = (HERE / "loops.ll").read_text()
    batch = []
    linear = {}
    for fn in rp.extract.iter_functions(text):
        plans = forward.search(fn, loop_visits=16)
        # Linear ranking takes precedence over the bounded walk. Replay both
        # certificates so a new ranking cannot suppress the exact path tests.
        step = plans["StepBound"]
        if step.get("ranking") == "linear":
            linear[fn["name"]] = step
            plans["StepBound"] = {"visits": 16}
        else:
            assert step == {"visits": 16}
        batch.append((rp.declaration(fn), dict(name=fn["name"], plans=plans)))
    assert set(linear) == {"choose_trip_count", "copy_twice", "poison_count"}
    proposed = forward.loop_bounds(batch)
    limits = {row["name"]: row["plans"]["StepBound"]["limit"] for _, row in proposed
              if "StepBound" in row["plans"]}
    assert limits == {"choose_trip_count": 15, "rotate_switch": 10, "copy_twice": 14, "skip_cycle": 2}
    # Losing the bound must not discard an independently checked selector.
    assert any(row["name"] == "optional_spin" and "Dispatch" in row["plans"] for _, row in proposed)
    ns = "Solver.Certificate.LoopBound"
    checks = []
    chunks = [forward.HEADER]
    for definition, row in batch:
        chunks.append(definition)
        name = row["name"]
        fn = f"fn_{name}"
        if name in linear:
            checks.append(forward.statement(len(checks), fn, "StepBound", linear[name]))
        if name in limits:
            checks.append(forward.statement(len(checks), fn, "StepBound", row["plans"]["StepBound"]))
            checks.append(f"theorem cert_{len(checks)} : {ns}.bound {fn} 16 ≠ some {limits[name]-1} "
                          ":= by decide +kernel\n")
        else:
            checks.append(f"theorem cert_{len(checks)} : {ns}.bound {fn} 16 = none := by decide +kernel\n")

    # The first arm finishes in three visits. The other arm is still pending.
    checks.append(f"theorem cert_{len(checks)} : {ns}.bound fn_choose_trip_count 3 = none "
                  ":= by decide +kernel\n")
    for i, (name, old, new) in enumerate([
            ("choose_trip_count", "sub nuw i8 %i, 1", "sub nuw i8 %i, 0"),
            ("rotate_switch", "i8 2, label %done", "i8 4, label %done"),
            ("copy_twice", "icmp ult i32 %next, 2", "icmp ult i32 %x, 2"),
            ("skip_cycle", "br i1 false", "br i1 true"),
            ("copy_twice", "load i32, ptr %src", "call i32 @unknown(ptr %src)")]):
        assert old in text
        changed = next(f for f in rp.extract.iter_functions(text.replace(old, new)) if f["name"] == name)
        chunks.append(f"namespace Changed{i}\n{rp.declaration(changed)}end Changed{i}\n")
        checks.append(f"theorem cert_{len(checks)} : {ns}.bound Changed{i}.fn_{name} 16 = none "
                      ":= by decide +kernel\n")
    rp.cache.run_lean("".join(chunks + checks), len(checks), rp.cache.MEMORY_MIB)
    print(f"Checked {len(linear)} linear and {len(limits)} path bounds, "
          f"{len(checks) - len(limits) - len(linear)} negative cases")


def store_payloads():
    # Only the guarded edge justifies the flagged addition. The call can
    # return poison, but the saved phi value must survive the return.
    text = """
define void @write_loop(ptr %p) {
entry:
  br label %loop
loop:
  %i = phi i8 [ 0, %entry ], [ %next, %body ]
  %more = icmp ult i8 %i, 31
  br i1 %more, label %body, label %done
body:
  %r = call i8 @read_byte()
  %next = add nuw i8 %i, 1
  store i8 %next, ptr %p
  br label %loop
done:
  ret void
}
"""
    fn, = rp.extract.iter_functions(text)
    plan = rp.store_plan(fn)
    assert plan
    chunks = [rp.HEADER]
    call = "call i8 @read_byte()"
    replies = [call, 'call i8 asm sideeffect "mov $1, $0", "=r,r,~{memory}"(i8 %i)',
               "call i8 @llvm.expect.i8(i8 %i, i8 0)"]
    for i, reply in enumerate(replies):
        caller, = rp.extract.iter_functions(text.replace(call, reply))
        candidate = rp.store_plan(caller)
        assert candidate
        chunks.append(f"namespace Reply{i}\n{rp.declaration(caller)}end Reply{i}\n" +
                      rp.store_theorem(i, f"Reply{i}.fn_write_loop", candidate))

    result = text.replace("store i8 %next", "store i8 %r")
    for i, changed in enumerate([
            *(result.replace(call, reply) for reply in replies),
            result.replace(call, "load i8, ptr %p"),
            text.replace("[ %next, %body ]", "[ poison, %body ]"),
            # Starting at one makes this step wrap; from zero it does not.
            text.replace("[ 0, %entry ]", "[ 1, %entry ]").replace("%i, 1", "%i, 255")], len(replies)):
        bad, = rp.extract.iter_functions(changed)
        assert rp.store_plan(bad) is None
        chunks.append(f"namespace Bad{i}\n{rp.declaration(bad)}end Bad{i}\n"
                      f"theorem cert_{i} : Reduced.checkPlan Bad{i}.fn_write_loop "
                      f"(Reduced.storePlan {plan['cuts']}) = false := by decide +kernel\n")
    rp.cache.run_lean("".join(chunks), len(chunks) - 1, rp.cache.MEMORY_MIB)


def main():
    store_payloads()
    loop_bounds()
    text = (HERE / "selectors.ll").read_text()
    functions = {f["name"]: f for f in rp.extract.iter_functions(text)}
    proofs = {k: rp.infer(v) for k, v in functions.items()}
    assert {n for n, p in proofs.items() if p is None} == {"unknown_shift", "poison_backedge"}
    chunks = [rp.HEADER]

    def replay(fn, cuts, expected):
        index = len(chunks) - 1
        code = rp.declaration(fn)
        name = f"Replay{index}.fn_{rp.extract.lean_symbol(fn['name'])}"
        chunks.append(f"namespace Replay{index}\n{code}end Replay{index}\n"
                      f"theorem cert_{index} : Reduced.check {name} "
                      f"{rp.certificate(cuts)} = {str(expected).lower()} := by decide +kernel\n")

    def reject(fn, cuts):
        replay(fn, cuts, False)

    def mutated(old, new, name):
        fn = next(f for f in rp.extract.iter_functions(text.replace(old, new)) if f["name"] == name)
        assert rp.infer(fn) is None
        reject(fn, proofs[name])

    # Both 0 & 10 and 5 & 10 are zero, so the back edge fixes %next at 5.
    stable = proofs["bounded_cycle"]
    assert stable["loop", "loop"]["%next"] == rp.Span(5, 5)
    # With mask 7, widening overshoots 12. Narrowing must recover the shift
    # bound, and the old singleton certificate must fail on the new loop.
    cycle = next(f for f in rp.extract.iter_functions(text.replace("and i8 %n, 10", "and i8 %n, 7"))
                 if f["name"] == "bounded_cycle")
    widened = rp.infer(cycle)
    assert widened["loop", "loop"]["%next"] == rp.Span(5, 12)
    reject(cycle, stable)
    loop = proofs["guarded_count"]
    assert loop["loop", "body"]["%i"] == rp.Span(0, 126)
    assert loop["body", "loop"]["%next"] == rp.Span(1, 127)
    missing = loop.copy()
    del missing["body", "loop"]
    reject(functions["guarded_count"], missing)
    forged = loop.copy()
    forged["body", "loop"] = {"%next": rp.Span(1, 126)}
    reject(functions["guarded_count"], forged)
    forged = proofs["masked_shift"].copy()
    forged["", "entry"] = {"%x": rp.WORD, "%n": rp.Span(0, 31)}
    reject(functions["masked_shift"], forged)
    mutated("ult i8 %i, 127", "ult i8 %i, 128", "guarded_count")
    mutated("and i32 %n, 31", "and i32 %n, 63", "masked_shift")
    mutated("and i8 %n, 15", "and i8 %n, 255", "extended_count")
    mutated("or disjoint i8 4, %field", "or disjoint i8 8, %field", "packed_divisor")
    mutated("or disjoint i8 4, %field", "or disjoint i8 4, poison", "packed_divisor")
    mutated("[ %a, %loop ]", "[ poison, %loop ]", "swap")
    mutated("br i1 %t,", "br i1 poison,", "baseline")
    reject(functions["unknown_shift"], proofs["masked_shift"])

    # Reading the just-written first phi here would miss the poison from
    # its old binding. A parallel swap must read both old bindings.
    bad = text.replace("[ 2, %entry ]", "[ poison, %entry ]")
    bad = bad.replace("icmp eq i32 %shifted, %a", "icmp eq i32 %shifted, 0")
    swap = next(f for f in rp.extract.iter_functions(bad) if f["name"] == "swap")
    assert rp.infer(swap) is None
    reject(swap, proofs["swap"])
    # A first-visit constant guard must not survive widening.
    changing = proofs["changing_guard"]
    assert ("loop", "done") in changing and ("loop", "body") in changing
    for edge in (("loop", "done"), ("loop", "body")):
        forged = changing.copy()
        del forged[edge]
        reject(functions["changing_guard"], forged)
    # Constant selectors need no cut for the other successor. Once the selector
    # varies, the same certificate no longer covers the execution.
    assert ("loop", "dead") not in proofs["dead_arm"]
    assert ("entry", "dead") not in proofs["dead_case"]
    mutated("and i8 %i, 0", "and i8 %limit, 1", "dead_arm")
    mutated("and i32 %x, 0", "and i32 %x, 1", "dead_case")
    rejected = len(chunks) - 1
    replay(functions["changing_guard"], changing, True)
    replay(functions["dead_arm"], proofs["dead_arm"], True)
    replay(functions["dead_case"], proofs["dead_case"], True)
    replay(functions["bounded_cycle"], stable, True)
    replay(cycle, widened, True)
    # The shared high bit survives an overlapping plain OR.
    assert rp.binary("or", {}, 8, rp.Span(8, 11), rp.Span(8, 8)) == rp.Span(8, 11)
    plain = text.replace("or disjoint i8 4, %field", "or i8 4, %field")
    assert plain != text
    for source in (text, plain):
        fn = next(f for f in rp.extract.iter_functions(source) if f["name"] == "packed_divisor")
        cuts = rp.infer(fn)
        assert cuts is not None
        replay(fn, cuts, True)
    rp.cache.run_lean("".join(chunks), len(chunks) - 1, rp.cache.MEMORY_MIB)
    print(f"Checked both OR forms and rejected {rejected} invalid certificates")


def pointers():
    """Replay the extracted comparisons, including the branches that consume them."""
    chunks = [rp.HEADER]
    checks = []

    def branch(name, params, comparison, layout=""):
        fn, = rp.extract.iter_functions(f"""{layout}
@g = global i8 0
@h = global i8 0
define i32 @{name}({params}) {{
entry:
  %c = icmp {comparison}
  br i1 %c, label %t, label %f
t:
  ret i32 1
f:
  ret i32 0
}}
""")
        return fn

    def compare(name, params, comparison):
        fn = branch(name, params, comparison)
        chunks.append(rp.declaration(fn))
        cuts = rp.infer(fn)
        assert cuts is not None
        checks.append(f"Reduced.check fn_{name} {rp.certificate(cuts)} = true")
        return rp.certificate(cuts)

    null_cuts = compare("isnull", "ptr %p", "eq ptr %p, null")
    compare("equal", "ptr %p, ptr %q", "eq ptr %p, %q")
    compare("different", "ptr %p, ptr %q", "ne ptr %p, %q")
    compare("global", "", "eq ptr @g, null")
    compare("globals", "", "eq ptr @g, @h")
    compare("less", "ptr %p, ptr %q", "ult ptr %p, %q")
    compare("signedLess", "ptr %p", "slt ptr %p, null")
    compare("literal", "ptr %p", "eq ptr %p, inttoptr (i32 -1 to ptr)")
    compare("space", "ptr addrspace(3) %p", "eq ptr addrspace(3) %p, null")
    compare("narrow", "i32 %x", "eq i32 %x, 0")
    compare("wide", "i64 %x", "eq i64 %x, 0")
    checks.extend([
        'Dispatch.check fn_isnull [("entry", ["p"])] false = true',
        'Dispatch.check fn_global [] false = true',
        'runEntry fn_isnull 4 [0] = some 1',
        'runEntry fn_isnull 4 [0xffff888100000000] = some 0',
        'runEntry fn_isnull 4 [ptrOf 7 0] = some 0',
        'runEntry fn_isnull 4 [ptrOf 7 0x100000000] = some 0',
        'runEntry fn_equal 4 [ptrOf 7 16, ptrOf 9 16] = some 0',
        'runEntry fn_equal 4 [ptrOf 7 16, ptrOf 7 16] = some 1',
        'runEntry fn_different 4 [ptrOf 7 0, ptrOf 9 0] = some 1',
        'runEntry fn_different 4 [ptrOf 7 0, ptrOf 7 0] = some 0',
        'runEntry fn_global 4 [] = some 0',
        'runEntry fn_global 4 [] {mem := Mem.empty, globalAddr := fun _ => 0} = some 1',
        'runEntry fn_globals 4 [] = some 0',
        'runEntry fn_globals 4 [] {mem := Mem.empty, globalAddr := fun _ => ptrOf 8 0} = some 1',
        'runEntry fn_less 4 [ptrOf 7 0, ptrOf 7 0x100000000] = some 1',
        'runEntry fn_signedLess 4 [0xffff888100000000] = some 1',
        'runEntry fn_literal 4 [0xffffffff] = some 1',
        'runEntry fn_space 4 [ptrOf 5 0] = some 0',
        'runEntry fn_narrow 4 [0x100000000] = some 1',
        'runEntry fn_wide 4 [ptrOf 7 0] = some 1',
    ])
    for bit in (0, 1):
        checks.append('runEntry fn_less 4 [ptrOf 7 16, ptrOf 9 16] '
                      f'{{mem := Mem.empty, ptrOrder := fun _ _ _ => {str(bool(bit)).lower()}}} = some {bit}')
    for name, expression in (("badLeft", "eq ptr poison, null"), ("badRight", "ne ptr null, poison")):
        fn = branch(name, "", expression)
        assert rp.infer(fn) is None
        chunks.append(rp.declaration(fn))
        checks.append(f"runEntry fn_{name} 4 [] = none")
    assert rp.read({}, "@g", 64) == rp.WORD
    for fn in (branch("unsupported", "ptr %p", "eq ptr %p, getelementptr (i8, ptr @g, i64 8)"),
               branch("layout", "ptr %p", "eq ptr %p, null", 'target datalayout = "e-p:32:32"'),
               branch("nonintegral", "ptr addrspace(3) %p", "eq ptr addrspace(3) %p, null",
                      'target datalayout = "e-p:64:64-ni:3"')):
        assert rp.infer(fn) is None and "Instr.extram" in rp.declaration(fn)
        chunks.append(rp.declaration(fn))
        checks.append(f"Reduced.check fn_{fn['name']} {null_cuts} = false")
        checks.append(f"runEntry fn_{fn['name']} 4 [0] = none")
    for i, test in enumerate(checks):
        chunks.append(f"theorem cert_{i} : {test} := by decide +kernel\n")
    rp.cache.run_lean("".join(chunks), len(checks), rp.cache.MEMORY_MIB)
    print(f"Checked {len(checks)} comparison regressions")


def choices():
    path = HERE / "choices.ll"
    source = path.read_text()
    _, functions, bindings, graph = rp.inventory([path])
    posts, plans, ranks = rp.analyze(functions, bindings, graph)
    names = {fn["name"]: i for i, fn in enumerate(functions)}
    assert posts[names["fixed_address"]] == rp.Span(7, 7)
    assert posts[names["choose_address"]] == rp.Span(3, 7)
    cases = [rp.HEADER, *(rp.declaration(fn) for fn in functions)]
    checks = [
        "runEntry fn_select_address 4 [1] = some 0",
        "runEntry fn_select_address 4 [0] = some 1",
        "runEntry fn_phi_address 4 [1] = some 1",
        "runEntry fn_phi_address 4 [0] = some 0",
        "runEntry fn_fixed_address 4 [] = some 7",
        "runEntry fn_known_arm 4 [32] = some 1",
    ]
    # Nested array types and quoted predecessor names must not swallow
    # the other alternative. Unsupported addresses remain unproved.
    phi = rp.extract.parse_one_insn(
        '%v = phi ptr [ getelementptr ([4 x i8], ptr @g, i64 1), %a ], '
        '[ inttoptr (i32 -1 to ptr), %"label,other" ]')
    assert phi["incoming"] == [("poison", "%a"), ("4294967295", '%"label,other"')]
    abi = rp.extract.DataLayout('target datalayout = "e-p:64:64-ni:3"', {})
    bad = rp.extract.parse_one_insn(
        "ret ptr addrspace(3) inttoptr (i64 9 to ptr addrspace(3))", abi=abi)
    assert bad["v"] == "poison"

    # These literals also cross typed uses outside comparisons.
    for name, expr, expected in [
        ("freeze_ptr", "freeze ptr inttoptr (i8 -1 to ptr)", "some 255"),
        ("cast_ptr", "ptrtoint ptr inttoptr (i64 4294967296 to ptr) to i64", "some 4294967296"),
        ("gep_ptr", "getelementptr i8, ptr inttoptr (i64 9 to ptr), i64 0", "some 9"),
        ("true_arm", "select i1 true, ptr inttoptr (i8 7 to ptr), ptr poison", "some 7"),
        ("unsupported", "select i1 true, ptr getelementptr ([4 x i8], ptr @g, i64 1), ptr null", "none"),
    ]:
        ty = "i64" if expr.startswith("ptrtoint") else "ptr"
        fn, = rp.extract.iter_functions(f"""target datalayout = "e-p:64:64"
@g = global [4 x i8] zeroinitializer
define {ty} @{name}() {{
entry:
  %v = {expr}
  ret {ty} %v
}}
""")
        cases.append(rp.declaration(fn))
        checks.append(f"runEntry fn_{name} 3 [] = {expected}")
        if name == "true_arm":
            assert rp.propose(fn, {}, {}).post == rp.Span(7, 7)
    # An allocation has no modeled integer address. Truncating its packed
    # word would make two live objects compare equal.
    for name, params, body, expected in [
        ("two_objects", "", """  %a = alloca i8
  %b = alloca i8
  %x = ptrtoint ptr %a to i64
  %y = ptrtoint ptr %b to i64
  %c = icmp eq i64 %x, %y
  %v = zext i1 %c to i64""", [("", "none")]),
        ("global_address", "", "  %v = ptrtoint ptr @g to i64", [("", "none")]),
        ("flat_address", "ptr %p", """  %x = ptrtoint ptr %p to i32
  %v = zext i32 %x to i64""", [("4294967301", "some 5")]),
    ]:
        fn, = rp.extract.iter_functions(f"""target datalayout = "e-p:64:64"
@g = global i8 0
define i64 @{name}({params}) {{
entry:
{body}
  ret i64 %v
}}
""")
        cases.append(rp.declaration(fn))
        checks.extend(f"runEntry fn_{name} 8 [{args}] = {result}" for args, result in expected)
    for i, prop in enumerate(checks):
        cases.append(f"theorem cert_{i} : {prop} := by decide +kernel\n")
    rp.cache.run_lean("".join(cases), len(checks), rp.cache.MEMORY_MIB)

    chunks = [rp.HEADER]
    for name, changes in [
        ("select_address", [("e-p:64:64", "e-p:32:32"),
                            ("i1 %pick, ptr inttoptr", "i1 poison, ptr inttoptr")]),
        ("phi_address", [("inttoptr (i32 -1 to ptr)", "poison")]),
        ("known_arm", [("and i1 false, false", "and i1 true, true")]),
        ("choose_count_in_block", [("i64 63", "i64 64"), ("i64 63", "i64 poison")]),
        ("use_choice", [("i8 3", "i8 0"), ("freeze ptr %p", "freeze ptr poison"),
                        ("18446744073709551623", "18446744073709551680")]),
    ]:
        selected = rp.dispatch(names[name], functions, bindings, posts, plans)
        assert selected
        chunks.append(rp.theorem(len(chunks)-1, functions, selected, ranks))
        for old, new in changes:
            changed = list(rp.extract.iter_functions(source.replace(old, new)))
            j = len(chunks)-1
            defs, refs = rp.table(j, changed, selected, ranks)
            chunks.append(defs + f"theorem cert_{j} : Reduced.checkTable [{', '.join(refs)}] "
                          "= false := by decide +kernel\n")
    rp.cache.run_lean("".join(chunks), len(chunks)-1, rp.cache.MEMORY_MIB)
    print(f"Checked {len(checks)} concrete choices and {len(chunks)-1} certificate cases")


def calls():
    paths = [HERE / "calls.ll", HERE / "comparisons.ll"]
    sources = [path.read_text() for path in paths]
    _, functions, bindings, graph = rp.inventory(paths)
    posts, plans, ranks = rp.analyze(functions, bindings, graph)
    names = {fn["name"]: i for i, fn in enumerate(functions)}
    assert posts[names["choose_count"]] == rp.Span(0, 15)
    assert posts[names["divisor"]] == rp.Span(2, 9)
    assert ranks[names["even_step"]] == ranks[names["odd_step"]]
    assert ranks[names["bounded"]] < ranks[names["choose_count"]]
    assert posts[names["nonzero_address"]] == rp.Span(1, 32)
    assert posts[names["quotient"]] == rp.Span(1, 31)
    assert posts[names["remainder"]] == rp.Span(0, 31)
    for name in ("divisor", "untrusted_response", "stack_read", "constant_read"):
        assert rp.dispatch(names[name], functions, bindings, posts, plans) is None
    chunks = [rp.HEADER]
    rejected = 0

    def replay(name, *mutations):
        nonlocal rejected
        index = len(chunks) - 1
        root = names[name]
        selected = rp.dispatch(root, functions, bindings, posts, plans)
        assert selected
        original = rp.theorem(index, functions, selected, ranks)
        chunks.append(original)
        for old, new in mutations:
            changed = [fn for source in sources
                       for fn in rp.extract.iter_functions(source.replace(old, new))]
            # Replay exactly the old proposals against the changed bodies.
            # Recomputing the cutpoints could hide a stale summary.
            j = len(chunks) - 1
            defs, refs = rp.table(j, changed, selected, ranks)
            assert any(rp.declaration(functions[i]) != rp.declaration(changed[i]) for i in selected)
            rows = ", ".join(refs)
            chunks.append(defs + f"theorem cert_{j} : Reduced.checkTable [{rows}] = false "
                          ":= by decide +kernel\n")
            rejected += 1

    # The caller needs the callee's checked range. A single newly reachable
    # poison alternative invalidates the old table.
    assert posts[names["masked_count"]] == rp.Span(0, 15)
    assert rp.infer(functions[names["shift_by_mask"]]) is None
    assert rp.infer(functions[names["touching"]]) is None
    replay("shift_by_mask", ("ult i32 %low, 16", "ult i32 %low, 15"),
           ("and i32 %n, 15", "and i32 %n, 31"),
           ("ult i32 %low, 16", "ult i32 poison, 16"))
    replay("away_from_zero", ("eq i32 %d, 0", "eq i32 %d, 1"),
           ("eq i32 %d, 0", "ne i32 %d, 0"))
    replay("negative_byte", ("slt i8 %neg, 0", "ult i8 %neg, 0"),
           ("or disjoint i8 %low, -128", "or disjoint i8 %low, 8"))

    replay("use_count", ("and i32 %x, 15", "and i32 %x, 31"),
           ("i32 1, %k", "i32 65536, %k"),
           ("sdiv i32 %shift, -3", "sdiv i32 -2147483648, -1"))
    # The checked callee bounds k by 15, so 1 << k cannot be signed minimum.
    negated = [fn for source in sources
               for fn in rp.extract.iter_functions(source.replace("sdiv i32 %shift, -3",
                                                                  "sdiv i32 %shift, -1"))]
    root = names["use_count"]
    assert rp.declaration(negated[root]) != rp.declaration(functions[root])
    selected = rp.dispatch(root, negated, bindings, posts, plans)
    assert selected
    chunks.append(rp.theorem(len(chunks) - 1, negated, selected, ranks))
    replay("recursive_client", ("ret i32 0", "ret i32 poison"))
    replay("use_divisor", ("ret i32 9", "ret i32 0"),
           ("udiv i32", "udiv exact i32"))
    replay("use_address", ("i64 %base, 1", "i64 %base, 0"), ("i64 64, %offset", "i64 62, %offset"))
    replay("unused_response", ("i32 %v, 2", "i32 %v, 1073741824"),
           ("@llvm.umin.i32(i32 %x", "@llvm.umin.i32(i32 poison"))
    root = names["packed_count"]
    assert rp.infer(functions[root]) is None
    selected = rp.dispatch(root, functions, bindings, posts, plans)
    assert selected and selected[root].dependencies == (names["bounded"],)
    # Both endpoints 1 and 16 miss bit 3, but the interior value 8 sets it.
    # Bit 6 is disjoint, but the resulting shift always exceeds the width.
    replay("packed_count", ("or disjoint i32 %field, 32", "or disjoint i32 %field, 8"),
           ("or disjoint i32 %field, 32", "or disjoint i32 %field, 64"),
           ("and i32 %x, 15", "and i32 %x, 31"))
    for callee in ("quotient", "remainder"):
        root = names["use_" + callee]
        assert rp.infer(functions[root]) is None
        selected = rp.dispatch(root, functions, bindings, posts, plans)
        assert selected and selected[root].dependencies == (names[callee],)
    replay("use_quotient", ("i32 63, i32 5", "i32 64, i32 5"),
           ("i32 63, i32 5", "i32 63, i32 4"),
           ("udiv i32 %n, %d", "udiv exact i32 %n, %d"),
           ("i32 2, i32 5", "i32 0, i32 5"),
           ("urem i32 %q, 32", "urem i32 %q, 31"))
    replay("use_remainder", ("i32 7, i32 32", "i32 7, i32 33"),
           ("i32 7, i32 32", "i32 0, i32 32"),
           ("urem i32 %x, %d", "urem i32 poison, %d"))
    rp.cache.run_lean("".join(chunks), len(chunks)-1, rp.cache.MEMORY_MIB)
    print(f"Checked {len(chunks)-1-rejected} call certificates and rejected {rejected} mutations")


if __name__ == "__main__":
    _check_inventory()
    ashr.main()
    exact_shifts.main()
    addition.main()
    bitwise.main()
    extrema.main()
    equality_guard.main()
    exact_division.main()
    funnel.main()
    funnel_multiple.main()
    variable_funnel.main()
    leading_zeros.main()
    modular_product.main()
    guard_bounds.main()
    switch_bounds.main()
    signed_guard.main()
    population.main()
    signed_remainder.main()
    constant_quotient.main()
    signed_product.main()
    signed_shift.main()
    reversal.main()
    subtraction.main()
    truncation.main()
    trailing_zeros.main()
    unsigned_saturation.main()
    signed_saturation.main()
    main()
    scaling.main()
    pointers()
    choices()
    calls()
    overflow_pair.main()
    ashr_negative_i16.main()
    bswap_divisor_i16.main()
    bswap_word.main()
    exact_zero_i16.main()
    freeze_count.main()
    leading_shift_i32.main()
    logical_count.main()
    negative_max.main()
    population_divisor.main()
    population_high_byte.main()
    quotient.main()
    remainder_boundary.main()
    remainder_identity_i16.main()
    saturation_ceiling.main()
    select_poison.main()
    sign_crossing.main()
    sign_extension.main()
    signed_division.main()
    trailing_zero_poison.main()
    truncation_i16.main()
    unsigned_residue.main()
    usub_zero.main()
    zero_extension.main()
