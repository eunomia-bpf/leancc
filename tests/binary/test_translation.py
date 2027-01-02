"""Replay exact symbols, reject wrong argument and branch, and count functions once."""
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "solver/isa"))
import tv


def test_unique_pairs():
    row = {"symbols": ["f", "alias"]}
    definition = ("one.ll", {"name": "f"})
    pairs = tv.linked_value.unique_pairs
    assert list(pairs([row], {"f": [1]}, {"f": [definition]})) == [(row, "f", definition)]
    assert not list(pairs([row], {"f": [1, 2]}, {"f": [definition]}))
    assert not list(pairs([row], {"f": [1]}, {"f": [definition, definition]}))
    assert not list(pairs([row], {"f": [1]}, {"f": [definition], "alias": [definition]}))


def test_prevailing():
    strong = ("a", {"header": "define dso_local i32 @f() {"})
    weak = ("b", {"header": "define weak i32 @f() {"})
    local = ("c", {"header": "define internal i32 @f() {"})
    assert tv.prevailing([weak, strong]) == [strong]
    for pair in ([strong, strong], [weak, weak], [local, weak], [local, strong]):
        assert tv.prevailing(pair) == pair


def test_positional_abi():
    def accepts(head, params="i32 %x"):
        return tv.positional_abi({"header": f"define {head} @f({params}) {{"})

    assert accepts("dso_local i32") and accepts("internal fastcc i32") and accepts("ccc i32")
    assert accepts("i32", "ptr %nest, ptr align 8 %byval, ptr byref(%struct.inreg) %p")
    assert tv.positional_abi({"header": 'define i32 @"a(b"(i32 %x) section "nest" {'})
    for convention in ("coldcc", "cc 10", "x86_fastcallcc", "win64cc", "preserve_mostcc"):
        assert not accepts(f"{convention} i32"), convention
    for params in ("ptr nest %c, i32 %x", "ptr byval(i32) align 4 %p", "i32 inreg noundef %x",
                   "ptr swiftself %s", "ptr swifterror %e", "i64 alignstack(16) %x"):
        assert not accepts("i32", params), params


def test_translation():
    bodies = {
        "choose": "test %edi,%edi; je 1f; mov %edi,%eax; ret; 1: mov $7,%eax; ret",
        "flipped": "test %edi,%edi; jne 1f; mov %edi,%eax; ret; 1: mov $7,%eax; ret",
        "literal": "mov $7,%eax; ret",
        "diamond": "test %edi,%edi; je 1f; mov %edi,%eax; jmp 2f; 1: mov $7,%eax; 2: ret",
        "selectval": "mov $7,%eax; test %edi,%edi; cmovne %edi,%eax; ret",
        "isequal": "xor %eax,%eax; cmp $3,%edi; sete %al; ret",
        "scaled": "lea (,%rdi,4),%eax; and $127,%eax; ret",
        "shifted": "mov %edi,%eax; shr $3,%eax; ret",
        "arithmetic": "mov %edi,%eax; sar $3,%eax; ret",
        "byte": "movzbl %dil,%eax; ret",
        "signedbyte": "movsbl %dil,%eax; ret",
        "sixth": "endbr64; nop; mov %r9d,%eax; ret",
        "complement": "mov %edi,%eax; not %eax; ret",
        "poison": "mov %edi,%eax; inc %eax; ret",
        "negative": "mov %edi,%eax; neg %eax; ret",
        "increase": "mov %edi,%eax; inc %eax; ret",
        "decrease": "mov %edi,%eax; dec %eax; ret",
        "product": "lea (,%rdi,4),%eax; ret",
        "missed": "mov %edi,%eax; cmp $37,%edi; cmove %esi,%eax; ret",
        "wrong": "mov $8,%eax; ret",
        "wrongreg": "mov $7,%ecx; ret",
        "slot": "push $7; pop %rax; ret",
        "badslot": "push $8; pop %rax; ret",
        "readword": "mov (%rdi),%eax; ret",
        "offset": "mov 4(%rdi),%eax; ret",
        "ranged": "mov (%rdi),%eax; ret",
        "globalword": "mov field(%rip),%eax; ret",
        "otherfield": "mov neighbor(%rip),%eax; ret",
        "bounded": "lea (,%rdi,4),%ecx; cmp $1073741823,%edi; mov $-1,%eax; cmovbe %ecx,%eax; ret",
        "unexpected_write": "mov %edi,(%rsi); mov $7,%eax; ret",
        "attrrange": "mov $7,%eax; ret",
        "attrrange_noundef": "mov $7,%eax; ret",
        "attrnonnull": "mov $7,%eax; ret",
        "attrnonnull_noundef": "mov $7,%eax; ret",
        # The static chain travels in R10, so %x is in EDI and not in ESI.
        "nestwrong": "mov %esi,%eax; ret",
        "nestright": "mov %edi,%eax; ret",
        "second": "mov %esi,%eax; ret",
        "fast": "mov %esi,%eax; ret",
    }
    assembly = "".join(f".globl {name}\n.type {name},@function\n{name}: {body}\n"
                       f".size {name}, .-{name}\n" for name, body in bodies.items())
    # Distinct addresses with equal initial contents still differ on an open CPU.
    assembly += ".data\n" + "".join(
        f".globl {obj}\n.type {obj},@object\n{obj}: .long 5\n.size {obj},4\n"
        for obj in ("field", "neighbor"))
    branch = """  %cond = icmp eq i32 %x, 0
  br i1 %cond, label %yes, label %no
no:
  ret i32 %x
yes:
  ret i32 7"""
    expressions = {
        "choose": branch, "flipped": branch,
        "diamond": """  %cond = icmp eq i32 %x, 0
  br i1 %cond, label %yes, label %no
no:
  br label %join
yes:
  br label %join
join:
  %r = phi i32 [ 7, %yes ], [ %x, %no ]
  ret i32 %r""",
        "selectval": """  %cond = icmp eq i32 %x, 0
  %r = select i1 %cond, i32 7, i32 %x
  ret i32 %r""",
        "isequal": """  %cond = icmp eq i32 %x, 3
  %r = zext i1 %cond to i32
  ret i32 %r""",
        "scaled": """  %t = shl i32 %x, 2
  %r = and i32 %t, 127
  ret i32 %r""",
        "shifted": """  %r = lshr i32 %x, 3
  ret i32 %r""",
        "arithmetic": """  %r = ashr i32 %x, 3
  ret i32 %r""",
        "byte": """  %b = trunc i32 %x to i8
  %r = zext i8 %b to i32
  ret i32 %r""",
        "signedbyte": """  %b = trunc i32 %x to i8
  %r = sext i8 %b to i32
  ret i32 %r""",
        "sixth": "  ret i32 %six",
        **dict.fromkeys(("nestwrong", "nestright", "second", "fast"), "  ret i32 %x"),
        "complement": """  %r = xor i32 %x, -1
  ret i32 %r""",
        "poison": """  %r = add nuw i32 %x, 1
  ret i32 %r""",
        "negative": """  %r = sub i32 0, %x
  ret i32 %r""",
        "increase": """  %r = add i32 %x, 1
  ret i32 %r""",
        "decrease": """  %r = sub i32 %x, 1
  ret i32 %r""",
        "product": """  %r = mul i32 %x, 4
  ret i32 %r""",
        "missed": "  ret i32 %x",
        "readword": "  %v = load i32, ptr %x, align 4\n  ret i32 %v",
        "offset": "  %v = load i32, ptr %x, align 4\n  ret i32 %v",
        "ranged": "  %v = load i32, ptr %x, align 4, !range !0\n  ret i32 %v",
        "globalword": "  %v = load i32, ptr @field, align 4\n  ret i32 %v",
        "otherfield": "  %v = load i32, ptr @field, align 4\n  ret i32 %v",
        "bounded": """  %big = icmp ugt i32 %x, 1073741823
  %scaled = shl nuw i32 %x, 2
  %value = select i1 %big, i32 -1, i32 %scaled
  ret i32 %value""",
    }
    with tempfile.TemporaryDirectory(dir=ROOT / ".lake") as tmp:
        work = Path(tmp)
        image = work / "example"
        subprocess.run(["clang", "-target", "x86_64-linux-gnu", "-nostdlib", "-no-pie",
                        "-Wl,-e,choose", "-x", "assembler", "-", "-o", image],
                       input=assembly, text=True, check=True)
        ir = ['target triple = "x86_64-linux-gnu"\n@field = external global i32']
        # Poisonable result/parameter attributes without noundef must not earn a
        # universal receipt; the same attributes with noundef are immediate UB.
        signed = {
            "attrrange": ("define range(i32 0, 8) i32", "i32 range(i32 0, 8) %x"),
            "attrrange_noundef": ("define noundef range(i32 0, 8) i32",
                                  "i32 noundef range(i32 0, 8) %x"),
            "attrnonnull": ("define i32", "ptr nonnull %x"),
            "attrnonnull_noundef": ("define i32", "ptr noundef nonnull %x"),
            "nestwrong": ("define i32", "ptr nest %chain, i32 %x"),
            "nestright": ("define i32", "ptr nest %chain, i32 %x"),
            "second": ("define i32", "i32 %a, i32 %x"),
            "fast": ("define fastcc i32", "i32 %a, i32 %x"),
        }
        for name in bodies:
            term = expressions.get(name, "  ret i32 7")
            args = "ptr %x" if name in ("readword", "offset", "ranged") else "i32 %x"
            if name == "sixth":
                args += ", i32 %b, i32 %c, i32 %d, i32 %e, i32 %six"
            prefix, signed_args = signed.get(name, ("define i32", args))
            ir.append(f"{prefix} @{name}({signed_args}) {{\nentry:\n{term}\n}}")
        ir.append("!0 = !{i32 0, i32 8}")
        (work / "input.ll").write_text("\n".join(ir))
        # The weak body for wrong matches the bytes, but cannot replace its strong definition.
        (work / "weak.ll").write_text(
            "define weak i32 @literal(i32 %x) {\nentry:\n  ret i32 8\n}\n"
            "define weak i32 @wrong(i32 %x) {\nentry:\n  ret i32 8\n}\n")
        population = {}
        rows = list(tv.validate(image, work, work, population))
        assert population == dict(total_elf_symbols=len(bodies), matched_llvm_functions=len(bodies),
                                  eligible_candidates=len(bodies) - 5)
        assert {r["name"] for r in rows if r["kind"] == "universal_memory"} == {
            "slot", "readword", "globalword"}
        rejected = {"flipped", "wrong", "wrongreg", "badslot", "offset", "otherfield", "unexpected_write",
                    "ranged", "attrrange", "attrnonnull", "nestwrong", "nestright"}
        assert rejected.isdisjoint(r["name"] for r in rows)
        assert {r["name"] for r in rows if r["kind"] == "universal_constant"} == {
            "literal", "attrrange_noundef", "attrnonnull_noundef"}
        assert {r["name"] for r in rows if r["kind"] == "universal_symbolic"} == {
            "choose", "diamond", "selectval", "isequal", "scaled", "shifted",
            "arithmetic", "byte", "signedbyte", "negative", "increase", "decrease", "product",
            "sixth", "complement", "bounded", "second", "fast"}
        # The three seeds miss a mismatch at 37. No universal claim is possible.
        specific = [r for r in rows if r["kind"] == "specific_input"]
        assert {r["name"] for r in specific} == {"missed", "poison"}
        assert {r["seed"] for r in specific if r["name"] == "missed"} == {0, 1, 2**64-1}
        # A no-wrap violation has no scalar witness at the maximum input.
        assert {r["seed"] for r in specific if r["name"] == "poison"} == {0, 1}
        assert tv.report(rows, population) == dict(
            population, unmatched_entries=0, ineligible_matches=5,
            without_receipt=population["eligible_candidates"] - 26,
            universal_spills=1, universal_writes=0, universal_direct_calls=0, universal_tail_transfers=0,
            universal_const=3, universal_symbolic=18, universal_branching=4,
            universal_memory=3, universal_setcc=1, universal_void=0,
            universal_total=24, sample_only=2, contract_transfers=24,
            receipts=29, body_universal_const=0, body_universal_symbolic=0,
            body_universal_branching=0, body_universal_memory=0, body_universal_setcc=0,
            body_universal_void=0, body_universal_total=0, body_sample_only=0,
            body_receipts=0)
        # A substituted symbol must fail the file-bound theorem even when
        # both ranges have valid instruction boundaries.
        elf = tv.Elf(image)
        inputs = list(tv.candidates(elf, work, tv.translated.layout(elf.data)[1]))
        literal = next(r for r in inputs if r["name"] == "literal")
        wrong = next(r for r in inputs if r["name"] == "wrong")
        for stale in (dict(literal, slot=wrong["slot"]),
                      dict(literal, chunks=wrong["chunks"]),
                      dict(literal, body=literal["body"].replace("(7)", "(8)"))):
            try:
                list(tv.replay([(stale, None, [], 7)], work))
            except RuntimeError as exc:
                assert "decide" in str(exc)
            else:
                raise AssertionError("accepted mismatched symbol, bytes or SSA")

        # Flip JE in the linked image without changing the SSA or the symbol.
        choose = next(r for r in inputs if r["name"] == "choose")
        data = bytearray(elf.data)
        at = elf.sections[elf.index][4] + choose["pc"] - elf.base + len(choose["chunks"][0])
        assert data[at] == 0x74
        data[at] = 0x75
        image.write_bytes(data)
        (work / "input.ll").write_text(ir[1] + "\n")
        (work / "weak.ll").write_text("")
        assert list(tv.validate(image, work, work)) == []


def check_pairs(pairs, args, targets=(), layout=None, eligible=None):
    assembly, ir = [], [f'target datalayout = "{layout}"\n'] if layout else []
    for name in targets:
        assembly.append(f".globl {name}\n.type {name},@function\n{name}: ret\n.size {name},1\n")
        ir.append(f"declare i32 @{name}(i32)\n")
    for name, (ty, good, bad, term) in pairs.items():
        for sym, code in ((name, good), (name + "_bad", bad)):
            assembly.append(f".globl {sym}\n.type {sym},@function\n{sym}: {code}\n.size {sym}, .-{sym}\n")
            ir.append(f"define {ty} @{sym}({args}) {{\nentry:\n  {term}\n}}\n")
    # Keep the last multi-byte branch inside the disassembler's offset table.
    assembly.append("nop\n")
    with tempfile.TemporaryDirectory(dir=ROOT / ".lake") as tmp:
        work = Path(tmp)
        image = work / "guards"
        subprocess.run(["clang", "-target", "x86_64-linux-gnu", "-nostdlib", "-no-pie",
                        f"-Wl,-e,{next(iter(pairs))}", "-x", "assembler", "-", "-o", image],
                       input="".join(assembly), text=True, check=True)
        (work / "input.ll").write_text("".join(ir))
        population = {}
        rows = list(tv.validate(image, work, work, population))
        assert population["eligible_candidates"] == (2 * len(pairs) if eligible is None else eligible)
        return rows


def test_index_width():
    # A 32-bit index wraps in the low word, where -1(%rdi) borrows from the high one.
    pairs = {"displaced": ("i32", "mov -1(%rdi),%eax; ret", "mov -2(%rdi),%eax; ret",
                           """%p = getelementptr i8, ptr %x, i64 -1
  %v = load i32, ptr %p
  ret i32 %v""")}
    wide = check_pairs(pairs, "ptr %x", layout="e-p:64:64:64:64")
    assert [(r["name"], r["kind"]) for r in wide] == [("displaced", "universal_memory")]
    assert check_pairs(pairs, "ptr %x", layout="e-p:64:64:64:32", eligible=0) == []


def test_read_paths():
    # The mutations change only the second address, flag polarity, or data width.
    pairs = {
        "second": ("mov 8(%rdi),%eax; ret", "mov 4(%rdi),%eax; ret",
                   """%p = getelementptr i8, ptr %x, i64 8
  %v = load i32, ptr %p, align 4
  ret i32 %v"""),
        "pair": ("xor %eax,%eax; mov (%rdi),%ecx; cmp (%rsi),%ecx; sete %al; ret",
                 "xor %eax,%eax; mov (%rdi),%ecx; cmp (%rdi),%ecx; sete %al; ret",
                 """%a = load i32, ptr %x
  %b = load i32, ptr %y
  %c = icmp eq i32 %a, %b
  %r = zext i1 %c to i32
  ret i32 %r"""),
        "signed": ("xor %eax,%eax; cmpw $3,8(%rdi); setl %al; ret",
                   "xor %eax,%eax; cmpw $3,8(%rdi); setge %al; ret",
                   """%p = getelementptr i8, ptr %x, i64 8
  %v = load i16, ptr %p
  %c = icmp slt i16 %v, 3
  %r = zext i1 %c to i32
  ret i32 %r"""),
        "narrow": ("movzbl 2(%rdi),%eax; ret", "movzwl 2(%rdi),%eax; ret",
                   """%p = getelementptr i8, ptr %x, i64 2
  %v = load i8, ptr %p
  %r = zext i8 %v to i32
  ret i32 %r"""),
        "lowword": ("mov 8(%rdi),%eax; ret", "mov 12(%rdi),%eax; ret",
                    """%p = getelementptr i8, ptr %x, i64 8
  %v = load i64, ptr %p
  %r = trunc i64 %v to i32
  ret i32 %r"""),
        "selectread": ("xor %eax,%eax; cmpl $2,8(%rdi); jne 1f; mov (%rsi),%eax; 1: ret",
                       "xor %eax,%eax; cmpl $2,8(%rdi); je 1f; mov (%rsi),%eax; 1: ret",
                       """%p = getelementptr i8, ptr %x, i64 8
  %v = load i32, ptr %p
  %c = icmp eq i32 %v, 2
  %w = load i32, ptr %y
  %r = select i1 %c, i32 %w, i32 0
  ret i32 %r"""),
    }
    # An indexed argument must still compare equal to another with the same address.
    pairs["alias"] = (
        "mov (%rdi),%ecx; xor %eax,%eax; cmp %rsi,%rdi; sete %al; ret",
        "mov (%rdi),%ecx; xor %eax,%eax; ret",
        """%p = getelementptr i8, ptr %x, i64 0
  %v = load i32, ptr %p
  %c = icmp eq ptr %p, %y
  %r = zext i1 %c to i32
  ret i32 %r""")
    rows = check_pairs({k: ("i32", *v) for k, v in pairs.items()}, "ptr %x, ptr %y")
    assert {r["name"] for r in rows} == set(pairs)
    assert all(r["kind"] == "universal_memory" for r in rows)
    assert tv.report(rows)["universal_branching"] == 1
    assert tv.report(rows)["universal_setcc"] == 3


def test_scalar_guards_and_frames():
    pairs = {
        "frame": ("void", "endbr64; push %rbp; mov %rsp,%rbp; pop %rbp; ret",
                  "endbr64; push %rbp; mov %rsp,%rbp; nop; ret", "ret void"),
        "spill": ("i32", "endbr64; push %rdi; pop %rax; ret",
                  "endbr64; push %rsi; pop %rax; ret", "ret i32 %x"),
        "minimum": ("i32", "mov %edi,%eax; cmp %esi,%edi; cmovg %esi,%eax; ret",
                    "mov %edi,%eax; cmp %esi,%edi; cmovle %esi,%eax; ret",
                    """%c = icmp sgt i32 %x, %y
  %r = select i1 %c, i32 %y, i32 %x
  ret i32 %r"""),
        "variable": ("i32", "mov %esi,%ecx; mov %edi,%eax; shr %cl,%eax; ret",
                     "mov %esi,%ecx; mov %edi,%eax; shl %cl,%eax; ret",
                     """%n = and i32 %y, 31
  %r = lshr i32 %x, %n
  ret i32 %r"""),
    }
    rows = check_pairs(pairs, "i32 %x, i32 %y")
    assert {r["name"] for r in rows if r["kind"].startswith("universal")} == set(pairs)
    assert {r["name"] for r in rows if r["kind"] == "universal_memory"} == {"frame", "spill"}
    assert tv.report(rows)["universal_branching"] == 1
    assert tv.report(rows)["universal_void"] == 1


def test_result_ranges():
    # Even identical bytes need a proof of the declared return interval.
    choose = "mov $1,%eax; mov $-1,%ecx; test %edi,%edi; cmove %ecx,%eax; ret"
    term = """%c = icmp eq i32 %x, 0
  %r = select i1 %c, i32 -1, i32 1
  ret i32 %r"""
    rows = check_pairs({
        "wrap": ("range(i32 -1, 2) i32", choose, choose.replace("cmove", "cmovne"), term),
        "outside": ("range(i32 0, 2) i32", choose, choose.replace("cmove", "cmovne"), term),
        "upper": ("range(i32 -1, 1) i32", choose, choose.replace("cmove", "cmovne"), term),
    }, "i32 %x")
    assert [(r["name"], r["kind"], r["bounds"]) for r in rows] == [
        ("wrap", "universal_symbolic", (2**32 - 1, 2))]

    # noundef must not hide a result range: a return of 1 satisfies [0,2),
    # a return of 2 earns neither a universal nor a sample receipt, with
    # and without noundef.
    ok_term, bad_term = "  ret i32 1", "  ret i32 2"
    rows = check_pairs({
        "noundef_ok": ("noundef range(i32 0, 2) i32", "mov $1,%eax; ret", "mov $2,%eax; ret", ok_term),
        "noundef_bad": ("noundef range(i32 0, 2) i32", "mov $2,%eax; ret", "mov $1,%eax; ret", bad_term),
        "plain_ok": ("range(i32 0, 2) i32", "mov $1,%eax; ret", "mov $2,%eax; ret", ok_term),
        "plain_bad": ("range(i32 0, 2) i32", "mov $2,%eax; ret", "mov $1,%eax; ret", bad_term),
    }, "")
    assert [(r["name"], r["kind"], r["bounds"]) for r in rows] == [
        ("noundef_ok", "universal_constant", (0, 2)),
        ("plain_ok", "universal_constant", (0, 2))]


def test_nonnull_pointer_result():
    # A nonnull result promise is not established by zero-returning bytes.
    assembly = "".join(
        f".globl {name}\n.type {name},@function\n{name}: xor %eax,%eax; ret\n"
        f".size {name}, .-{name}\n" for name in ("plain", "nonnull"))
    ir = (
        'target triple = "x86_64-linux-gnu"\n'
        "define ptr @plain(ptr %x) {\nentry:\n  ret ptr null\n}\n"
        "define noundef nonnull ptr @nonnull(ptr %x) {\nentry:\n  ret ptr null\n}\n")
    with tempfile.TemporaryDirectory(dir=ROOT / ".lake") as tmp:
        work = Path(tmp)
        image = work / "nonnull"
        obj = work / "nonnull.o"
        subprocess.run(["as", "-o", str(obj), "-"], input=assembly, text=True, check=True)
        subprocess.run(["ld", "-e", "plain", "-o", str(image), str(obj)], check=True)
        (work / "input.ll").write_text(ir)
        elf = tv.Elf(image)
        loads = tv.translated.layout(elf.data)[1]
        projections = {r["name"]: r for r in tv.body_candidates(elf, work, loads)}
        assert set(projections) == {"plain", "nonnull"}
        assert not projections["plain"]["body_only"]
        assert projections["nonnull"]["body_only"] and projections["nonnull"]["nonnull_result"]
        population = {}
        rows = list(tv.validate(image, work, work, population))
        assert population["eligible_candidates"] == 2
        assert [(r["name"], r["kind"]) for r in rows] == [("plain", "universal_constant")]
        totals = tv.report(rows, population)
        assert totals["universal_const"] == 1 and totals["universal_total"] == 1
        assert totals["sample_only"] == 0 and totals["contract_transfers"] == 1
        assert totals["body_universal_total"] == 0 and totals["body_receipts"] == 0

    rows = check_pairs({
        "valid_address": ("noundef nonnull ptr", "mov $16,%eax; ret", "xor %eax,%eax; ret",
                          "ret ptr inttoptr (i64 16 to ptr)"),
    }, "ptr %x")
    assert [(r["name"], r["bounds"]) for r in rows] == [("valid_address", (1, 0))]


def test_report_partitions_body_only():
    # One projection-only PC, one default PC, one PC in both scopes: the
    # body-only receipt must not raise default transfers or sample counts.
    receipts = [
        {"pc": 0x1000, "kind": "universal_constant", "body_only": True},
        {"pc": 0x2000, "kind": "universal_symbolic"},
        {"pc": 0x3000, "kind": "universal_constant"},
        {"pc": 0x3000, "kind": "universal_constant", "body_only": True},
        {"pc": 0x4000, "kind": "specific_input", "body_only": True},
        {"pc": 0x5000, "kind": "specific_input"},
    ]
    totals = tv.report(receipts)
    assert totals["contract_transfers"] == 2
    assert totals["universal_total"] == 2 and totals["sample_only"] == 1
    assert totals["body_universal_total"] == 2 and totals["body_sample_only"] == 1
    assert totals["body_universal_const"] == 2 and totals["body_receipts"] == 3


def test_stores():
    source = """%q = getelementptr i8, ptr %x, i64 8
  store i64 %y, ptr %q, align 8
  ret void"""
    good = "mov %rsi,8(%rdi); ret"
    cases = {
        "field": ("void", good, "mov %rsi,16(%rdi); ret", source),
        "width": ("void", good, "mov %esi,8(%rdi); ret", source),
        "payload": ("void", good, "mov %rdi,8(%rdi); ret", source),
        "zero": ("void", "movb $0,(%rdi); ret", "movb $1,(%rdi); ret",
                 "store i8 0, ptr %x\n  ret void"),
    }
    rows = check_pairs(cases, "ptr %x, i64 %y")
    assert {r["name"] for r in rows} == set(cases)
    assert tv.report(rows)["universal_writes"] == len(cases)


def test_calls():
    source = """%r = call i32 @helper(i32 %x)
  ret i32 %r"""
    guarded = """%c = icmp eq i32 %x, 0
  br i1 %c, label %end, label %go
go:
  %r = call i32 @helper(i32 %x)
  br label %end
end:
  ret void"""
    cases = {
        "direct": ("i32", "call helper; ret", "call neighbor; ret", source),
        "result": ("i32", "call helper; ret", "call helper; xor %eax,%eax; ret", source),
        "argument": ("i32", "call helper; ret", "xor %edi,%edi; call helper; ret", source),
        "saved": ("i32", "push %rbx; call helper; pop %rbx; ret",
                  "push %rbx; call helper; nop; ret", source),
        "forward": ("i32", "jmp helper", "jmp neighbor", source),
        "conditional": ("void", "test %edi,%edi; je 1f; jmp helper; 1: ret",
                        "test %edi,%edi; jne 1f; jmp helper; 1: ret", guarded),
        "loadarg": ("i32", "mov (%rsi),%edi; jmp helper", "mov 4(%rsi),%edi; jmp helper",
                    "%v = load i32, ptr %p\n  " + source.replace("%x", "%v")),
    }
    rows = check_pairs(cases, "i32 %x, ptr %p", targets=("helper", "neighbor"))
    assert {r["name"] for r in rows} == set(cases)
    counts = tv.report(rows)
    assert counts["universal_direct_calls"] == 4
    assert counts["universal_tail_transfers"] == 3
    assert counts["universal_branching"] == counts["universal_spills"] == 1


def load_tests(loader, tests, pattern):
    return unittest.TestSuite(unittest.FunctionTestCase(fn) for name, fn in globals().items()
                              if name.startswith("test_"))


if __name__ == "__main__":
    unittest.main()
