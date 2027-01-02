"""Share one identity check, SSA emission and audited replay across properties."""
from collections import Counter, deque
from contextlib import ExitStack
from functools import partial
from hashlib import sha1, sha256
import json
import re
from urllib.parse import quote

import cache
import reduced_product as rp
import scc_summary
import forward
from forward import intrinsic
from summary import extract

PROPERTIES = {
    "read_only": ("ReadOnly", "no RAM or MMIO writes by the executing LLVM CPU"),
    "step_bounds": ("StepBound", "upper bound on steps by the executing LLVM CPU"),
    "defined_stores": ("DefinedStores", "no poison shared stores by the executing LLVM CPU"),
    "access_order": ("AccessOrder", "no LLVM read by the issuing CPU after a RAM or MMIO write"),
}
# Reported inside the named property, with separate receipts: the machine differs.
RETURNING = {"returning_" + k: k for k in ("read_only", "step_bounds", "defined_stores", "access_order")}
# Slot accesses and markers run on frame memory, so these rows use another machine.
# Only functions that no ordinary search proposes, so no row overlaps.
PRIVATE = {"private_read_only": ("read_only", False),
           "private_access_order": ("access_order", False),
           "private_returning_read_only": ("read_only", True),
           "private_returning_access_order": ("access_order", True)}
# Write exclusion over read-only inline assembly, conditional on instruction binding.
TEMPLATES = "template_read_only"
# Step bounds across straight-line inline assembly, conditional on instruction binding.
STEP_TEMPLATES = "template_step_bounds"
# Cyclic functions, so no row overlaps the acyclic step-bound search.
LOOPS = "loop_step_bounds"
RETURNING_LOOPS = "returning_loop_step_bounds"
# Functions with `asm goto`, on the machine that also takes its branches.
GOTOS = "goto_step_bounds"
# Every row that bounds steps. None is proposed over an unresolved operand.
STEP_BOUNDS = ("step_bounds", "returning_step_bounds", STEP_TEMPLATES, LOOPS,
               RETURNING_LOOPS, GOTOS)
X86_LIB = cache.ROOT / ".lake/packages/x86lean/.lake/build/lib/lean"
# Linked inline bindings also import Arm.Exec and CompCert.Cfrontend.Csyntax.
TEMPLATE_LIBS = (X86_LIB, cache.ROOT / ".lake/packages/lnsym/.lake/build/lib/lean",
                 cache.ROOT / ".lake/packages/compcertlean/compcert-port/.lake/build/lib/lean",
                 cache.ROOT / ".lake/packages/edsl/.lake/build/lib/lean")
RETURNING_CLAIMS = {
    "read_only": ("no RAM or MMIO writes by own steps; callee writes excluded", "ReadOnly"),
    "step_bounds": ("upper bound on own steps; each returning call counts once, callee steps excluded",
                    "StepBound"),
    "defined_stores": ("no poison shared stores by own steps; callee stores excluded",
                       "DefinedStores"),
    "access_order": ("no own read after an own RAM or MMIO write; callee accesses excluded",
                     "AccessOrder"),
}


SCALAR = rp.SCALAR | {"icmp", "select", "zext", "sext", "trunc", "gep", "load",
                      "alloca", "phi", "freeze"}


def lowered(fn):
    """Accept pointer casts, checked arithmetic and aggregate members.

    A cast can lose pointer provenance, and an untracked member is any word or
    poison, so only properties that hold for every register value may use this.
    """
    def accepts(ins):
        if "pointer_bits" in ins:
            return True
        if ins["op"] == "call":
            return "checked" in ins
        # A member of a checked pair reads a field; any other member is
        # arbitrary, and both run to completion.
        return ins["op"] in ("extractvalue", "insertvalue") and ("idx" in ins or "member" in ins)

    return accepts


TWO_WORDS = r"\{ (?:i(?:[1-9]|[1-5]\d|6[0-4])|ptr), (?:i(?:[1-9]|[1-5]\d|6[0-4])|ptr) \}"
FIELD = re.compile(rf"extractvalue {TWO_WORDS} (%[\w.$-]+), ([01])(?=\s*(?:,\s*!|$))")


def call_fields(fn):
    """Model a field read of a two-word result of a call that may return.

    The returning-call machine leaves the register pairs arbitrary when the
    selected CPU resumes, so both fields of the result are arbitrary words.
    A read of any other aggregate stays unmodelled, since it would only fault.
    """
    # Assembly results count too. The planners decide which statements they admit.
    results = {i["result"] for _, ins in fn["blocks"] for i in ins
               if may_return(i) or i["op"] == "call_asm"}

    def annotate(ins):
        if ins["op"] == "extractvalue" and "idx" not in ins:
            field = FIELD.match(ins["raw"])
            if field and field[1] in results:
                return dict(ins, v=field[1], idx=int(field[2]), call_field=True)
        return ins

    return dict(fn, blocks=[(label, [annotate(i) for i in ins]) for label, ins in fn["blocks"]])


def read_only_candidate(fn, *, calls=False):
    """Restrict search to operations with an explicit SSA emitter."""
    modelled = lowered(fn)
    return rp.terminated(fn, lambda i: i["op"] in SCALAR or intrinsic(i) or modelled(i)
                         or calls and may_return(i)) is not None


def barrier(ins):
    """Mirror SSA.external: a blank assembly template executes no instruction."""
    return ins["op"] == "call_asm" and all(c in " \t\r\n" for c in ins["text"])


def linked_barrier(site):
    """A zero-instruction SSA call with a compiler marker and no data dependencies."""
    return (site["triple"].startswith("x86_64-") and not site["callbr"] and not site["successors"]
            and barrier(dict(op="call_asm", text=site["text"]))
            and site["kind"] == "emptyMemoryClobber" and site["flags"] == ["sideeffect"]
            and not site["operands"] and site["result"] is None and site["signature"] == "void"
            and "memory" in site["clobbers"]
            and site["constraints"] == ",".join("~{" + c + "}" for c in site["clobbers"]))


def external_call(ins):
    """A call with no scalar evaluator: only the returning-call machine resumes it."""
    return barrier(ins) or ins["op"] == "call" and "checked" not in ins and not intrinsic(ins)


# Mirror SSA.writeFree.
WRITE_FREE = {"llvm.returnaddress", "llvm.frameaddress.p0", "llvm.prefetch.p0", "llvm.trap",
              "llvm.debugtrap", "llvm.ubsantrap", "llvm.donothing"}


def may_return(ins):
    """Mirror SSA.external: inline assembly and other intrinsics act for the caller."""
    name = ins.get("callee") or "llvm."
    return barrier(ins) or (external_call(ins) and bool(
        ins.get("indirect") or not name.startswith("llvm.") or name in WRITE_FREE))


READ_LOADS = {"movb", "movw", "movl", "movq"}
READ_SCANS = {m + s for m in ("tzcnt", "lzcnt", "popcnt", "bsf", "bsr") for s in ("", "w", "l", "q")}
SLOT = re.compile(r"\$(?:\d|\{\d:[A-Za-z]\})")


GPR = re.compile(r"%(?:[re]?(?:[abcd]x|[sd]i|[bs]p)|[abcd]l|[sd]il|[bs]pl|r(?:[89]|1[0-5]))")
CC = "o no b c nae ae nb nc e z ne nz be na a nbe s ns p pe np po l nge ge nl le ng g nle".split()


def read_instruction(text):
    words = [w for w in re.split(r"[ ,\t]", text) if w]
    if len(words) == 1:
        return words[0] in {"pause", "nop", "endbr64", "ud2", "cbw", "cwde", "cdqe", "cwd",
                            "cdq", "cqo", "cltd", "cqto", "cltq"}
    if len(words) == 2:
        op, dst = words
        return bool(GPR.fullmatch(dst) and (re.fullmatch(r"(neg|not|inc|dec)[bwlq]?", op)
                                            or op.startswith("set") and op[3:] in CC))
    if len(words) != 3:
        return False
    op, src, dst = words
    reg = GPR.fullmatch(dst)
    if not (reg or SLOT.fullmatch(dst)):
        return False
    if op in READ_LOADS and src[:4] in ("%fs:", "%gs:") and SLOT.fullmatch(src[4:]):
        return True
    value = SLOT.fullmatch(src) or GPR.fullmatch(src)
    if op in {"lea", "leal", "leaq"}:
        return bool(value or src in {"0(%rip)", "(%rip)", "${1:c}(%rip)"})
    return bool(value and (op in READ_SCANS or re.fullmatch(r"(cmp|test)[bwlq]?|bt[wlq]?", op)
                           or op.startswith("cmov") and op[4:] in CC
                           or re.fullmatch(r"mov[zs](b[wlq]|w[lq])|movslq", op)
                           or reg and re.fullmatch(r"(mov[bwlq]|(and|or|xor|add|sub|adc|sbb)[bwlq]?)", op)))


def read_template(ins):
    """Mirror Isa.ReadTemplate.kind. Lean decides; this only selects proposals."""
    if ins["op"] != "call_asm":
        return False
    text = ins["text"].replace("\\09", "\t")
    return all(map(read_instruction, re.split(r";|\n|\\0[Aa]", text)))


def template_candidate(fn):
    """Functions the returning search rejects only for their read templates."""
    modelled = lowered(fn)
    if not any(read_template(i) for _, ins in fn["blocks"] for i in ins):
        return False
    return rp.terminated(fn, lambda i: i["op"] in SCALAR or intrinsic(i) or modelled(i)
                         or may_return(i) or read_template(i)) is not None


# Mirror Isa.StraightTemplate. Lean decides; this only selects proposals.
SIZED = ("mov lea add adc sub sbb and or xor inc dec neg not cmp test shl shr sar xadd xchg "
         "cmpxchg bt bts btr btc bsf bsr tzcnt lzcnt popcnt push pop pushf popf").split()
STRAIGHT = {m + s for m in SIZED for s in ("", "b", "w", "l", "q")} | set(
    "sti cli pause mfence lfence sfence cmpxchg8b cmpxchg16b sete setne setz setnz sets setns "
    "setc setnc seta setae setb setbe setl setle setg setge seto setno".split())


def straight_template(ins):
    text = re.sub(r"\\0[Aa]", "\n", ins["text"]).replace("\\09", " ")
    # Other escapes, quotes and block comments could hide a line break or `#`.
    if any(mark in text for mark in ("\\", "/*", '"', "'")):
        return False
    locked = False
    for line in text.split("\n"):
        for part in line.split("#", 1)[0].split(";"):
            words = [w for w in re.split(r"[ \t]", part) if w]
            if words[:1] == ["lock"]:
                if locked and len(words) == 1:
                    return False
                locked, words = True, words[1:]
            if words:
                if words[0] not in STRAIGHT:
                    return False
                locked = False
    return not locked


def calls_out(fn):
    return any(external_call(i) for _, ins in fn["blocks"] for i in ins)


def has_assembly(fn):
    return any(i["op"] == "call_asm" for _, ins in fn["blocks"] for i in ins)


def assembly_classes(fn):
    """Receipt fields: any assembly statement, and any whose template is not blank."""
    # Escapes are decoded for this count only; admission keeps the printed text.
    return dict(assembly=has_assembly(fn),
                nonblank_assembly=any(i["op"] == "call_asm" and extract.asm_text(i["site"]).strip(" \t\r\n")
                                      for _, ins in fn["blocks"] for i in ins))


def resumable(ins):
    """Mirror StepBound.AsmGoto: an inline-assembly `callbr` without outputs."""
    return ins["op"] == "callbr" and "site" in ins and not ins.get("result")


def step_plan(fn, *, calls=False, assembly=False, templates=False, gotos=False):
    """Propose longest-path budgets for scalar CFGs, optionally with returning calls.

    `calls` admits returning calls and `assembly` admits body assembly
    statements; `intrinsic` and `lowered` instructions are always admitted.
    `templates` also admits straight-line assembly statements, each counted
    once, conditional on the text check.
    """
    # An assembly statement counts once, like a returning call.
    body = (SCALAR | {"store"} | ({"call"} if calls else set())
            | ({"call_asm"} if assembly else set()))
    cfg = []
    modelled = lowered(fn)
    for label, ins in fn["blocks"]:
        if not ins or any(
                i["op"] not in body and not intrinsic(i) and not modelled(i)
                and not (calls and barrier(i))
                and not (templates and i["op"] == "call_asm" and straight_template(i))
                for i in ins[:-1]):
            return None
        last = ins[-1]
        op = last["op"]
        if op not in rp.TERMS and not (gotos and resumable(last)):
            return None
        # emit_block inserts a truncation before narrow register switches.
        narrow = op == "switch" and int(last["ty"][1:]) < 64 and last["v"].startswith("%")
        targets = ([t.lstrip("%") for t in (last["t"], *last["other"])] if op == "callbr"
                   else rp.successors(last))
        cfg.append((label, len(ins) + int(narrow), targets))
    if not any(b == "entry" for b, _, _ in cfg):
        return None
    if bound := scc_summary.rank_blocks(cfg, [], {}):
        return dict(bound[0]), bound[1]
    return None


def returning_step_plan(fn):
    """Only functions outside the call-free search, so the two rows never overlap."""
    if calls_out(fn) or has_assembly(fn):
        return step_plan(fn, calls=True, assembly=True)
    return None


def template_step_plan(fn):
    """Functions with a non-blank assembly statement, so no other step row overlaps."""
    if any(i["op"] == "call_asm" and not barrier(i) for _, ins in fn["blocks"] for i in ins):
        return step_plan(fn, calls=True, templates=True)
    return None


def goto_step_plan(fn):
    """Only functions with an `asm goto`, which no other step-bound search admits.

    The branching row's replay guard rejects non-blank body assembly, so such
    mixed functions stay unproposed here.
    """
    if any(resumable(ins[-1]) for _, ins in fn["blocks"] if ins):
        return step_plan(fn, calls=True, gotos=True)
    return None


def ascending_plan(product):
    """Use the fixed point itself for small increasing self loops.

    An edge with a byte-sized range needs at most 256 singleton bands.
    Wider ranges retain the symbolic linear proof. Recheck all cutpoints
    in Lean, including the exit and the weaker step-entry environment.
    """
    cuts = product.step_cuts
    if not cuts or product.cuts is not cuts:
        return None
    blocks = product.blocks
    ranks = {}
    for label, body in blocks.items():
        if body[-1]["op"] == "switch":
            return None
        if label not in rp.successors(body[-1]):
            continue
        env = cuts.get((label, label), {})
        for phi in body:
            if phi["op"] != "phi":
                return None
            key = rp.incoming(phi, label, product.slot)
            span = env.get(key)
            if not span or span.hi is None or not span.lo < span.hi < 256:
                continue
            if not any(i["op"] == "add" and i["lhs"] == phi["result"] and
                       i["rhs"] == "1" and i["result"] == key for i in body):
                continue
            top = {**env, key: rp.Span(span.hi, span.hi)}
            if any(dst == label for dst, _ in rp.transfer(body, label, product.slot, top, {})):
                continue
            ranks[label] = key[1:], span.hi - span.lo
            break
        if label not in ranks:
            return None
    if not ranks:
        return None

    ids = {edge: i for i, edge in enumerate(sorted(cuts))}
    cfg, costs, links = [], {}, {}
    for edge in ids:
        pred, label = edge
        body = blocks[label]
        targets = [(label, dst) for dst in rp.successors(body[-1])]
        if any(t not in ids for t in targets):
            return None
        links[edge] = [ids[t] for t in targets]
        bands = ranks[label][1] if pred == label else 0
        costs[edge] = forward.block_cost(body) * (1 + bands)
        cfg.append(("entry" if not pred else edge, costs[edge], set(targets) - {edge}))
    result = scc_summary.rank_blocks(cfg, [], {})
    if not result:
        return None
    credits, limit = result
    credit = dict(credits)
    rows, parts = [], []
    for edge in ids:
        pred, label = edge
        cut = rp.cutpoint(pred, label, cuts[edge])
        total = costs[edge] + credit.get("entry" if not pred else edge, 0)
        yes, no = (links[edge] + [0, 0])[:2]
        rank = "none"
        if pred == label:
            key, bands = ranks[label]
            span = cuts[edge]["%" + key]
            parts.append(dict(index=ids[edge], key=key, lo=span.lo, hi=span.hi,
                              credit=total, cost=forward.block_cost(blocks[label])))
            rank = f"some ({json.dumps(key)}, [0, {bands}])"
        rows.append(f"⟨{cut}, {total}, {yes}, {no}, {rank}⟩")
    return dict(limit=limit, rows="#[" + ", ".join(rows) + "]",
                ranking="ascending", induction=len(ranks), bands=parts, points=len(rows))


def ascending_certificate(i, name, plan):
    """Split reductions on large bodies. Each segment rejoins the same table."""
    ns = f"Ascending{i}"
    limit = plan["limit"]
    code = [f"namespace {ns}\nopen Solver.Certificate.InductiveBound\n",
            f"private def table : Table := {plan['rows']}\n"]
    ranked = {r["index"]: r for r in plan["bands"]}
    for j in range(plan["points"]):
        row = f"(table[{j}]'(by decide))"
        claim = f"private theorem row{j} : checkRow {name} table {row} = true := "
        if j not in ranked:
            code.append(claim + "by decide +kernel\n")
            continue
        band = ranked[j]
        lo, hi = band["lo"], band["hi"]
        span = hi - lo
        key = json.dumps(band["key"])
        code.append(f"private def b{j} : Block := ({name}.blocks.find? "
                    f"(·.label == {row}.cut.label)).get (by decide +kernel)\n")
        args = f"table {row} b{j} {key} {hi}"
        last = f"a{j}_{hi}"
        credit = band["credit"] - band["cost"] * span
        code.append(f"private theorem {last} : ascending {args} 0 {hi} {credit} = true := "
                    "by decide +kernel\n")
        for start in reversed(range(lo, hi, 32)):
            size = min(32, hi - start)
            credit = band["credit"] - band["cost"] * (start - lo)
            part, whole = f"p{j}_{start}", f"a{j}_{start}"
            code.append(f"private theorem {part} : segment {args} {size} {start} {credit} = true := "
                        "by decide +kernel\n")
            code.append(f"private theorem {whole} : ascending {args} {hi-start} {start} {credit} = true := "
                        f"joinSegments (j := {hi-start-size}) {part} {last}\n")
            last = whole
        code.append(claim + f"ascendingRow (b := b{j}) (key := {key}) (lo := {lo}) (hi := {hi}) "
                    f"(k := {span}) rfl (by decide +kernel) (by decide +kernel) {last}\n")
    count = plan["points"]
    code.append(f"private theorem allRows : table.all (checkRow {name} table) = true := by\n"
                "  apply Array.all_eq_true.mpr\n  intro j h\n"
                f"  change j < {count} at h\n  match j with\n")
    code.extend(f"  | {j} => exact row{j}\n" for j in range(count))
    code.append(f"  | n+{count} => omega\nend {ns}\n")
    code.append(f"theorem cert_{i} : Solver.Certificate.LoopBound.Verified {name} {limit} := "
                f"Solver.Certificate.InductiveBound.verified (rows := {ns}.table) "
                "(Bool.and_eq_true_iff.mpr ⟨by decide +kernel, Bool.and_eq_true_iff.mpr "
                f"⟨Bool.and_eq_true_iff.mpr ⟨{ns}.allRows, by decide +kernel⟩, by decide +kernel⟩⟩)\n")
    return "".join(code)


def offset_plan(fn):
    """Induct over incoming edges, carrying block-zero facts from pointer loads.

    Only the pricing graph can omit a transfer. Offset.check always receives
    the original, complete definition and checks why a jump is impossible.
    """
    blocks = dict(fn["blocks"])
    graph = {l: forward.edges(b[-1]) for l, b in blocks.items()}
    if ("entry" not in blocks or any(b[-1]["op"] not in forward.TERMS or
            not graph[l] <= blocks.keys() for l, b in blocks.items())):
        return None
    edges = {("", "entry"): set()}
    todo = deque(edges)
    stopped = {}
    live = set()
    while todo:
        edge = pred, label = todo.popleft()
        body = blocks[label]
        words = edges[edge].copy()
        demanded = forward.demanded_words(body)
        for pos, ins in enumerate(body[:-1]):
            op = ins["op"]
            if op == "phi" and rp.incoming(ins, pred, fn.get("entry_slot")) in edges[edge]:
                words.add(ins["result"])
            elif op == "load" and re.match(r"load (?:atomic )?(?:volatile )?ptr,", ins["raw"]):
                words.add(ins["result"])
            elif (op == "gep" and ins["base"] in words and ins["result"] in demanded
                  and ins["elem"] in ("i8", "i16", "i32", "i64", "ptr")
                  and len(ins["steps"]) == 1 and ins["steps"][0][1].lstrip("-").isdigit()
                  and int(ins["steps"][0][1])):
                stopped[edge] = pos
                break
        else:
            stopped.pop(edge, None)
            live.add(label)
            for target in graph[label]:
                successor = label, target
                if successor not in edges or not edges[successor] <= words:
                    edges[successor] = words & edges.get(successor, words)
                    todo.append(successor)
    if not stopped:
        return None

    # Keep the block cost, including any implicit switch truncation.
    pricing = {l: b if l in live else b[:-1] + [{"op": "unreachable"}] *
               (1 + forward.block_cost(b) - len(b)) for l, b in blocks.items()}
    residual = {l: graph[l] if l in live else set() for l in blocks}
    plan = forward.linear_bound(fn, pricing, residual, acyclic=True)
    if not plan:
        return None

    # Project away facts that no rejection or subsequent phi needs.
    wanted = {blocks[l][i]["base"] for (_, l), i in stopped.items()}
    while True:
        size = len(wanted)
        for body in blocks.values():
            for ins in body:
                if ins["op"] == "phi" and ins["result"] in wanted:
                    wanted.update(v for v, _ in ins["incoming"])
        if len(wanted) == size:
            break
    rows = []
    for edge in sorted(edges):
        keys = sorted(k[1:] for k in edges[edge] & wanted)
        index = f"some {stopped[edge]}" if edge in stopped else "none"
        if keys or edge in stopped:
            rows.append(f"(({json.dumps(edge[0])}, {json.dumps(edge[1])}), {json.dumps(keys)}, {index})")
    plan["flow"] = "[" + ", ".join(rows) + "]"
    plan["blockedEdges"] = len(stopped)
    return plan


def offset_certificate(i, name, plan, *, caller=False):
    goal, rule = (("VerifiedReturning", "returning") if plan.get("returning") else
                  ("Responding", "responding") if caller else ("Verified", "verified"))
    return (f"theorem cert_{i} : Solver.Certificate.LoopBound.{goal} {name} {plan['limit']} := "
            f"Solver.Certificate.InductiveBound.Linear.Offset.{rule} "
            f"(a := {plan['rows']}) (facts := {plan['flow']}) "
            "(by decide +kernel) (by decide +kernel)\n")


def _loop_step_plan(fn, product, calls):
    # An acyclic graph yields a (ranks, limit) pair, which step_plan covers.
    plan = forward.solve(fn, calls=calls, product=product, step_only=True).get("StepBound")
    if isinstance(plan, dict):
        if product and not calls and plan.get("ranking") == "linear":
            return ascending_plan(product) or plan
        return plan


def returning_loop_step_plan(fn, product=None):
    """Loops in functions with calls or assembly statements, on the returning machine."""
    if calls_out(fn) or has_assembly(fn):
        return _loop_step_plan(fn, product, True)
    return None


def loop_step_plan(fn, product=None):
    """Budgets for call-free loops whose edge certificates Lean can check directly."""
    return _loop_step_plan(fn, product, False)


def store_sources(fn, *, calls=False):
    """Infer a register invariant backwards from every store, including loop bodies."""
    if not fn["blocks"] or fn["blocks"][0][0] != "entry":
        return None
    # Only the exact tail recognized by DefinedStores.guarded can remove
    # a read premise. Lean checks the same operands on the emitted block.
    guarded = set()
    for _, body in fn["blocks"]:
        if len(body) >= 3:
            load, cmp, term = body[-3:]
            if (load["op"] == "load" and cmp["op"] == "icmp" and term["op"] == "cbr"
                    and load["result"] in (cmp["lhs"], cmp["rhs"])
                    and cmp["result"] == term["cond"]):
                guarded.add(load["result"])
    definitions, work = {}, []
    counts = Counter()
    for _, _, ins in extract.instructions(fn):
        op = ins["op"]
        counts[op] += 1
        if op in ("callbr", "invoke", "extram") or (
                op in ("call", "call_asm") and not intrinsic(ins) and "checked" not in ins
                and not (calls and may_return(ins))):
            return None
        if ins.get("result"):
            definitions[ins["result"]] = ins
        if op == "store":
            match = re.match(r"store (?:volatile )?(?:i\d+|ptr) ([%@\w.$-]+), ptr ", ins["raw"])
            if not match or "Val.undef" in extract.emit_insn(ins):
                return None
            work.append(match[1])
    if not work:
        return None
    names = set()
    reads = False
    while work:
        v = work.pop()
        if not v or extract.lean_val(v) in ("Val.undef", "Val.poison"):
            return None
        if not v.startswith("%") or v in names:
            continue
        names.add(v)
        ins = definitions.get(v)
        if ins is None:
            if v not in fn["pnames"]:
                return None
        elif ins["op"] == "load":
            reads |= v not in guarded
        elif ins["op"] == "phi" and all(not arg.startswith("%") for arg, _ in ins["incoming"]):
            work.extend(arg for arg, _ in ins["incoming"])
        elif any(ins.get("flags", {}).values()):
            return None
        elif ins["op"] in ("icmp", "and", "or", "xor", "add", "sub", "mul"):
            work.extend([ins["lhs"], ins["rhs"]])
        elif ins["op"] == "select":
            work.extend([ins["cond"], ins["t"], ins["f"]])
        elif ins["op"] in ("zext", "sext", "trunc"):
            work.append(ins["v"])
        elif ins["op"] == "gep":
            work.append(ins["base"])
            work.extend(index for _, index in ins["steps"])
        elif ins["op"] != "freeze":
            return None
    return sorted(v[1:] for v in names), reads, counts


def access_order(fn, calls=False):
    """Receipt fields for the access-order plan, or None."""
    order = access_plan(fn, calls=calls)
    if order:
        marked, counts = order
        return dict(marked=marked, loads=counts["load"], stores=counts["store"])


def access_plan(fn, *, calls=False):
    """Propagate the possibility of a prior store to a fixed point at joins and loops."""
    edges, loads, pending = {}, set(), []
    counts = Counter()
    for label, body in fn["blocks"]:
        if label in edges or not body or body[-1]["op"] not in ("br", "cbr", "switch", "ret", "unreachable"):
            return None
        stored = False
        for ins in body[:-1]:
            op = ins["op"]
            if (op in ("call", "call_asm", "extram", "invoke", "callbr") and not intrinsic(ins)
                    and not (calls and may_return(ins))):
                return None
            if op == "load":
                if stored:
                    return None
                loads.add(label)
            elif op == "store":
                stored = True
            counts[op] += 1
        edges[label] = rp.successors(body[-1])
        if stored:
            pending.extend(edges[label])
    if ("entry" not in edges or not loads or not counts["store"]
            or any(t not in edges for row in edges.values() for t in row)):
        return None
    marked = set()
    while pending:
        label = pending.pop()
        if label in loads:
            return None
        if label not in marked:
            marked.add(label)
            pending.extend(edges[label])
    return sorted(marked), counts


def plans(fn, product=None):
    """Search independently. A failed proposal gives no evidence for another property."""
    result = {}
    if read_only_candidate(fn):
        result["read_only"] = {}
    if bound := step_plan(fn):
        ranks, limit = bound
        result["step_bounds"] = dict(ranks=ranks, limit=limit)
    elif loop := loop_step_plan(fn, product):
        result[LOOPS] = loop
    if sources := store_sources(fn):
        keys, reads, counts = sources
        result["defined_stores"] = dict(registers=keys, loads=counts["load"], stores=counts["store"],
                                        residual=["softwareContract"] if reads else [])
    if order := access_order(fn):
        result["access_order"] = order
    return result


def returning_plans(fn, product=None):
    """Functions outside the call-free rows, so no row overlaps its call-free one.

    Only the step bound admits assembly other than blank barriers and read
    templates: it counts the statement and claims nothing about its effects.
    """
    fn = call_fields(fn)
    if product and product.blocks != dict(fn["blocks"]):
        product = None
    result = {}
    if bound := goto_step_plan(fn):
        result[GOTOS] = dict(ranks=bound[0], limit=bound[1])
    if template_candidate(fn):
        result["template_read_only"] = {"residual": ["binaryBinding"]}
    if bound := template_step_plan(fn):
        result[STEP_TEMPLATES] = dict(ranks=bound[0], limit=bound[1], residual=["binaryBinding"])
    if bound := returning_step_plan(fn):
        result["returning_step_bounds"] = dict(ranks=bound[0], limit=bound[1],
                                               **assembly_classes(fn))
    elif loop := returning_loop_step_plan(fn, product):
        result[RETURNING_LOOPS] = dict(loop, **assembly_classes(fn))
    if not calls_out(fn):
        return result
    if read_only_candidate(fn, calls=True):
        result["returning_read_only"] = {}
    # Only propose an empty ledger across returns. A callee may leave both
    # memory and its own result arbitrary, even for a previously read address.
    if (sources := store_sources(fn, calls=True)) and not sources[1]:
        keys, _, counts = sources
        result["returning_defined_stores"] = dict(registers=keys, loads=counts["load"],
                                                  stores=counts["store"])
    if order := access_order(fn, calls=True):
        result["returning_access_order"] = order
    return result


MARKERS = ("llvm.lifetime.start.p0", "llvm.lifetime.end.p0")


def slot_pointer(ins):
    """The register a load, store or lifetime marker names as its address.

    None for a store whose operands the emitter replaces by `undef`.
    """
    op, raw = ins["op"], ins.get("raw", "")
    if op == "load":
        found = re.match(r"load (?:volatile )?i\d+, ptr (%[\w.$-]+)", raw)
    elif op == "store":
        found = re.match(r"store (?:volatile )?i\d+ [^,]+, ptr (%[\w.$-]+)", raw)
        operands = found and extract.memory_operands(raw)
        if not operands or not re.fullmatch(extract.STORED, operands[1]):
            return None
    elif op == "call" and not ins.get("indirect") and ins.get("callee") in MARKERS:
        args = ins.get("args") or []
        return args[-1] if len(args) in (1, 2) else None
    else:
        return None
    return found and found[1]


def mentions(ins):
    """Every register in any operand field. Calls carry operands outside `raw`."""
    pending = [v
               for k, v in ins.items() if k != "result"]
    while pending:
        v = pending.pop()
        if isinstance(v, str):
            yield from re.findall(r"%[\w.$-]+", v)
        elif isinstance(v, dict):
            pending.extend(v.values())
        elif isinstance(v, (list, tuple)):
            pending.extend(v)


def without_slots(fn):
    """Mirror PrivateSlot.erase, or None when there is nothing to erase.

    Lean decides; this only selects proposals. A slot is kept only when no
    instruction mentions it other than as the address of an erased one.
    """
    body = [ins for _, _, ins in extract.instructions(fn)]
    definitions = Counter(i["result"] for i in body if i.get("result"))
    slots = {i["result"] for i in body if i["op"] == "alloca" and definitions[i["result"]] == 1
             and i["result"][1:] not in fn["pnames"] and i["result"] not in fn["pnames"]}
    for ins in body:
        if not slots:
            return None
        slots -= set(mentions(ins)) - {slot_pointer(ins)}
    blocks = [(label, [i for i in ins if slot_pointer(i) not in slots]) for label, ins in fn["blocks"]]
    return dict(fn, blocks=blocks) if blocks != fn["blocks"] else None


def private_plans(fn, proposed, returns_twice):
    """Propose the slot checks for properties the ordinary searches leave out."""
    erased = without_slots(fn)
    if erased is None:
        return {}
    result = {}
    for key, (base, returning) in PRIVATE.items():
        if base in proposed or "returning_" + base in proposed or (returning and returns_twice):
            continue
        if base == "read_only":
            if TEMPLATES in proposed or calls_out(erased) != returning:
                continue
            if read_only_candidate(erased, calls=returning):
                result[key] = {}
        elif calls_out(erased) == returning and (order := access_order(erased, returning)):
            result[key] = order
    return result


def functions(work, build, pack, inventory):
    data = extract.read_pack(pack)
    rules = extract.asm_global_rules(data["asm_globals"]) if "asm_globals" in data else {}
    pending = inventory.copy()
    for unit, path in cache.inputs(work / "ir", build):
        source = path.read_text()
        # The return model does not cover a call that returns more than once.
        returns_twice = re.search(r"\breturns_twice\b", source) is not None
        explicit = {}

        def lowered(name, source=source, explicit=explicit):
            if not explicit:
                explicit.update((f["name"], f) for f in extract.iter_functions(
                    source, asm_rules=rules, expand_addresses=True))
            return explicit[name]

        for fn in extract.iter_functions(source, asm_rules=rules):
            key = quote(fn["name"], safe="$") + "@" + unit
            ir_hash = sha1(extract.canon_fn(fn).encode()).hexdigest()[:16]
            if pending.pop(key, None) != ir_hash:
                raise ValueError("SSA identity mismatch: " + key)
            product = rp.ReducedProduct(fn)
            product.explicit = partial(lowered, fn["name"])
            yield unit, key, ir_hash, returns_twice, product
    if pending:
        raise ValueError("incomplete SSA replay")


def admitted(key, product, returns_twice):
    """The emitted body and the proposals it admits.

    An extra-model instruction admits no proposal. An unread operand admits
    no step bound.
    """
    fn = product.fn
    proposed = plans(fn, product) | ({} if returns_twice else returning_plans(fn, product))
    if not returns_twice and (plan := rp.store_plan(fn, product)):
        proposed["reduced_stores"] = plan
    proposed |= private_plans(fn, proposed, returns_twice)
    # The sweep's identity hashes the parsed body; field reads are for replay.
    definition, marker = rp.emit(call_fields(fn) if RETURNING.keys() & proposed else fn)
    # The step bound and the reduced store proof make no claim about
    # effects inside arbitrary assembly calls. Every other proposal
    # still requires a barrier, except read templates of a proposal
    # that checks them.
    strict = proposed.keys() - {"reduced_stores", "returning_step_bounds",
                                RETURNING_LOOPS}
    if proposed and (not marker or (strict and any(
            "site" in i and not barrier(i)
            and not (TEMPLATES in proposed and read_template(i))
            and not (STEP_TEMPLATES in proposed and straight_template(i))
            and not (GOTOS in proposed and resumable(i))
            for _, _, i in extract.instructions(fn)))):
        raise ValueError("unexpected assembly in SSA replay: " + key)
    if extract.has_extram(definition):
        return definition, {}
    if extract.unresolved(definition):
        for name in STEP_BOUNDS:
            proposed.pop(name, None)
    if "Val.undef" in definition:
        proposed.pop("access_order", None)
        proposed.pop("returning_access_order", None)
        proposed.pop("private_access_order", None)
        proposed.pop("private_returning_access_order", None)
    return definition, proposed


def candidates(work, build, pack, inventory, selectors=None):
    for unit, key, ir_hash, returns_twice, product in functions(work, build, pack, inventory):
        fn = product.fn
        if selectors:
            selectors(unit, ir_hash, returns_twice, product)
        definition, proposed = admitted(key, product, returns_twice)
        bodies = [(fn, definition, proposed, {})]
        # A compact body with an extra-model instruction admits nothing. Retry
        # with constant addresses made explicit at their use sites.
        if extract.has_extram(definition) and (lower := getattr(product, "explicit", None)):
            alt = lower()
            if alt["blocks"] != fn["blocks"]:
                code, claims = admitted(key, rp.ReducedProduct(alt), returns_twice)
                # Loop proposals are left out: the kernel rejects some on
                # explicit bodies, and one rejection stops the replay.
                claims.pop(LOOPS, None)
                claims.pop(RETURNING_LOOPS, None)
                bodies.append((alt, code, claims, dict(explicit_addresses=True)))
        for body, code, claims, extra in bodies:
            if claims:
                row = dict(unit=unit, name=fn["name"], blocks=len(body["blocks"]),
                           ir_hash=ir_hash, definition_sha256=sha256(code.encode()).hexdigest(),
                           **extra)
                yield row, code, claims


def certificate(i, name, key, plan):
    if key == TEMPLATES:
        return (f"theorem cert_{i} : Solver.EndToEnd.ReadOnly.VerifiedTemplates {name} :=\n"
                "  Solver.EndToEnd.ReadOnly.verifiedTemplates (by decide +kernel)\n")
    if key in PRIVATE:
        return private_certificate(i, name, key, plan)
    if key == GOTOS:
        ranks = ", ".join(f"({json.dumps(k)}, {v})" for k, v in plan["ranks"].items())
        return (f"theorem cert_{i} : Solver.EndToEnd.StepBound.VerifiedBranching {name} "
                f'[{ranks}] {plan["limit"]} :=\n'
                "  Solver.EndToEnd.StepBound.verifiedBranching (by decide +kernel)\n")
    if key == LOOPS and plan.get("ranking") == "ascending" and any(
            band["hi"] - band["lo"] > 32 for band in plan["bands"]):
        return ascending_certificate(i, name, plan)
    if key in (LOOPS, RETURNING_LOOPS):
        return forward.statement(i, name, "StepBound", plan, returns=key == RETURNING_LOOPS)
    if key == "reduced_stores":
        return rp.store_theorem(i, name, plan)
    if key == STEP_TEMPLATES:
        ranks = ", ".join(f"({json.dumps(k)}, {v})" for k, v in plan["ranks"].items())
        return (f"theorem cert_{i} : Solver.EndToEnd.StepBound.VerifiedTemplates {name} "
                f"[{ranks}] {plan['limit']} :=\n"
                "  Solver.EndToEnd.StepBound.verifiedTemplates (by decide +kernel)\n")
    base = RETURNING.get(key, key)
    module = "Solver.EndToEnd." + PROPERTIES[base][0]
    verified, theorem = (("VerifiedReturning", "verifiedReturning") if key in RETURNING
                         else ("Verified", "verified"))
    args = proof = ""
    if base == "step_bounds":
        ranks = ", ".join(f"({json.dumps(k)}, {v})" for k, v in plan["ranks"].items())
        args = f' [{ranks}] {plan["limit"]}'
    elif key == "returning_defined_stores":
        proof = f' (keys := {json.dumps(plan["registers"])})'
    elif key == "defined_stores":
        loads = "true" if plan["residual"] else "false"
        args = f' {{ keys := {json.dumps(plan["registers"])}, loads := {loads} }}'
    elif base == "access_order":
        proof = f' (m := {json.dumps(plan["marked"])})'
    return (f"theorem cert_{i} : {module}.{verified} {name}{args} :=\n"
            f"  {module}.{theorem}{proof} (by decide +kernel)\n")


def private_certificate(i, name, key, plan):
    base, returning = PRIVATE[key]
    suffix = "Returning" if returning else ""
    machine = "Solver.EndToEnd.PrivateSlot." + ("returning" if returning else "machine")
    if base == "read_only":
        accepts = "acceptsReturning" if returning else "accepts"
        return (f"theorem cert_{i} : Solver.EndToEnd.PrivateSlot.WritesExcluded {machine}\n"
                f"    (fun st => Solver.EndToEnd.ReadOnly.{accepts} st) {name} :=\n"
                f"  Solver.EndToEnd.PrivateSlot.readOnly_verified{suffix} (by decide +kernel)\n")
    return (f"theorem cert_{i} : Solver.EndToEnd.PrivateSlot.ReadsFirst {machine} {name} :=\n"
            f"  Solver.EndToEnd.PrivateSlot.readsFirst_verified{suffix} "
            f"(m := {json.dumps(plan['marked'])}) (by decide +kernel)\n")


def check(batch, guard=None):
    code = [f"import Solver.Flow.{m}\n" for m, _ in PROPERTIES.values()]
    code.append(rp.HEADER)
    templates = any(TEMPLATES in proposed for _, _, proposed in batch)
    if templates:
        code.insert(len(code) - 1, "import Solver.EndToEnd.AsmReadOnly\n")
    if any({LOOPS, RETURNING_LOOPS} & proposed.keys() for _, _, proposed in batch):
        code.insert(len(code) - 1, "import Solver.Certificate.InductiveBound\n")
    if any(PRIVATE.keys() & proposed.keys() for _, _, proposed in batch):
        code.insert(len(code) - 1, "import Solver.EndToEnd.PrivateSlot\n")
    count = 0
    for i, (row, definition, proposed) in enumerate(batch):
        code.append(f"namespace Input{i}\n{definition}\nend Input{i}\n")
        name = f'Input{i}.fn_{extract.lean_symbol(row["name"])}'
        for key, plan in proposed.items():
            code.append(certificate(count, name, key, plan))
            count += 1
    libs = TEMPLATE_LIBS if templates else ()
    return cache.run_locked("".join(code), count, cache.MEMORY_MIB, guard, libs)


tiers = rp.tiers


def replay(work, build, pack, lock, inventory, units, selectors=None):
    paths = {k: work / (k.replace("_", "-") + ".jsonl")
             for k in [*PROPERTIES, *RETURNING, *PRIVATE, "reduced_stores", TEMPLATES,
                       STEP_TEMPLATES, LOOPS, RETURNING_LOOPS, GOTOS]}
    totals = {k: Counter() for k in paths}
    assembly = Counter()
    with ExitStack() as stack, lock.open("a") as guard:
        streams = {k: stack.enter_context(p.open("w")) for k, p in paths.items()}
        inputs = candidates(work, build, pack, inventory["function_hashes"], selectors)
        for batch in cache.shards(inputs, 32):
            check(batch, guard)
            for row, _, proposed in batch:
                for key, plan in proposed.items():
                    receipt = dict(row, residual=[])
                    receipt.update(plan)
                    scope = units[row["unit"]].setdefault(key, Counter())
                    for counts in (totals[key], scope):
                        counts["checked"] += 1
                        if not receipt["residual"]:
                            counts["closed"] += 1
                    for subset in ("assembly", "nonblank_assembly"):
                        if receipt.get(subset):
                            assembly[key, subset, "checked"] += 1
                            assembly[key, subset, "closed"] += not receipt["residual"]
                    print(json.dumps(receipt, sort_keys=True), file=streams[key])
    def row(title, theorem, machine, key, **extra):
        return dict(property=title, unit="emitted SSA function", theorem=theorem,
                    machine=machine, **extra,
                    tiers=tiers(inventory["functions_extracted"], totals[key]),
                    receipts_sha256=sha256(paths[key].read_bytes()).hexdigest())
    result = {key: row(title, f"Solver.EndToEnd.{module}.verified",
                        "Klean.Llvm.Effect.Hardware.machine", key)
              for key, (module, title) in PROPERTIES.items()}
    result["defined_stores"]["reduced_product"] = rp.store_report(
        inventory["functions_extracted"], totals["reduced_stores"]["closed"])
    result["defined_stores"]["reduced_product"]["receipts_sha256"] = sha256(
        paths["reduced_stores"].read_bytes()).hexdigest()
    for key, base in RETURNING.items():
        title, module = RETURNING_CLAIMS[base]
        result[base]["returning_calls"] = row(
            title, f"Solver.EndToEnd.{module}.verifiedReturning",
            "Solver.EndToEnd.Dispatch.returning", key)
    for key, (base, returning) in PRIVATE.items():
        module = PROPERTIES[base][0]
        theorem = "readOnly" if base == "read_only" else "readsFirst"
        claim = RETURNING_CLAIMS[base][0] if returning else PROPERTIES[base][1]
        result[base]["private_slots_returning" if returning else "private_slots"] = row(
            claim + "; non-escaping stack slots are frame storage",
            f"Solver.EndToEnd.PrivateSlot.{theorem}_verified" + ("Returning" if returning else ""),
            "Solver.EndToEnd.PrivateSlot." + ("returning" if returning else "machine"), key)
    result["step_bounds"]["loops"] = row(
        "upper bound on steps by the executing LLVM CPU, functions with ranked loops",
        "Solver.Certificate.LoopBound.Verified", "Klean.Llvm.Effect.Hardware.machine", LOOPS)
    result["step_bounds"]["returning_loops"] = row(
        "upper bound on own steps, functions with ranked loops that make calls or "
        "execute assembly; callee steps excluded",
        "Solver.Certificate.LoopBound.VerifiedReturning",
        "Solver.EndToEnd.Dispatch.returning", RETURNING_LOOPS)
    # Subsets of the two returning rows. Nothing inside a statement is claimed.
    for row_key, key in (("returning_calls", "returning_step_bounds"),
                          ("returning_loops", RETURNING_LOOPS)):
        for name, subset in (("inline_assembly", "assembly"),
                             ("nonblank_assembly", "nonblank_assembly")):
            result["step_bounds"][row_key][name] = tiers(
                inventory["functions_extracted"],
                {c: assembly[key, subset, c] for c in ("checked", "closed")})
    result["step_bounds"]["asm_goto"] = row(
        "upper bound on own steps, functions with asm goto; each return and "
        "branch counts once, callee and assembly instructions excluded",
        "Solver.EndToEnd.StepBound.VerifiedBranching",
        "Solver.EndToEnd.StepBound.branching", GOTOS)
    result["read_only"]["read_templates"] = row(
        "no RAM or MMIO writes by own steps and recognized read templates; "
        "callee writes excluded", "Solver.EndToEnd.ReadOnly.verifiedTemplates",
        "Solver.EndToEnd.ReadOnly.templated", TEMPLATES, residual=["binaryBinding"])
    result["step_bounds"]["straight_templates"] = row(
        "upper bound on own steps; each returning call and straight-line assembly "
        "statement counts once, callee steps excluded",
        "Solver.EndToEnd.StepBound.verifiedTemplates",
        "Solver.EndToEnd.Dispatch.returning", STEP_TEMPLATES, residual=["binaryBinding"])
    return result
