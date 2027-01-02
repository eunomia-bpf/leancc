"""Regression cases for sparse joins, cutpoint ranking and ABI lowering."""
from pathlib import Path
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "solver/flow"))
import forward
from summary import extract


def function(body, layout="e-p:64:64-i64:64"):
    fn, = extract.iter_functions(f"""
target datalayout = "{layout}"
%pair = type {{ i8, i64 }}
define void @run(ptr %p, i64 %n, i1 %cond) {{
entry:
{body}
}}
""")
    return fn


DIAMOND = """
  br label %head
head:
  %i = phi i8 [ 7, %entry ], [ %next, %join ]
  %more = icmp ne i8 %i, 0
  br i1 %more, label %fork, label %exit
fork:
  br i1 %cond, label %left, label %right
left:
  br label %join
right:
  br label %join
join:
  %next = sub i8 %i, 1
  br label %head
exit:
  ret void"""


class Forward(unittest.TestCase):
    def test_shared_cuts(self):
        from unittest.mock import patch
        import tempfile
        from hashlib import sha1
        sys.path.insert(0, str(ROOT / "usecases/linux/scripts"))
        import dispatch
        import ssa
        import reduced_product as rp

        source = """@out = external global i8
define void @digits(i64 %x) {
entry:
  %seed = trunc i64 %x to i8
  br label %loop
loop:
  %i = phi i8 [ %seed, %entry ], [ %q, %loop ]
  %q = udiv i8 %i, 10
  store i8 %q, ptr @out
  %more = icmp ne i8 %q, 0
  br i1 %more, label %loop, label %done
done:
  ret void
}
"""
        fn, = extract.iter_functions(source)
        ir_hash = sha1(extract.canon_fn(fn).encode()).hexdigest()[:16]
        selectors, products = [], []

        def submit(unit, digest, twice, product):
            self.assertEqual(digest, ir_hash)
            products.append(product)
            selectors.append(dispatch.candidate(unit, product.fn, twice, product))
            self.assertIs(product.cuts, product.step_cuts)

        with tempfile.TemporaryDirectory(dir=ROOT / ".lake") as temp:
            work = Path(temp)
            (work / "ir").mkdir()
            (work / "ir/input.ll").write_text(source)
            with (patch.object(rp, "infer", wraps=rp.infer) as infer,
                  patch.object(forward.State, "advance", side_effect=AssertionError("second analysis"))):
                batch = list(ssa.candidates(work, None, ROOT / "tests/extractor/preempt.toml",
                                            {"digits@input.ll": ir_hash}, selectors=submit))
                self.assertEqual(infer.call_count, 1)
        (_, _, plans), = batch
        cuts = selectors[0][1]["cuts"]
        self.assertIs(cuts, plans["reduced_stores"]["cuts"])
        for (pred, label), env in products[0].cuts.items():
            self.assertIn(rp.cutpoint(pred, label, env), plans[ssa.LOOPS]["rows"])
        forward.cache.run_lean(dispatch.certificates(selectors), 1, forward.cache.MEMORY_MIB)
        ssa.check(batch)

    def test_short_arity_cuts(self):
        # A store can use all formal parameters. A step bound also
        # covers shorter argument lists and cannot import that fact.
        fn = function("""  store i64 %n, ptr %p
  ret void""")
        product = forward.reduced_product.ReducedProduct(fn)
        self.assertIn("%n", product.cuts["", "entry"])
        self.assertNotIn("%n", product.step_cuts["", "entry"])
        self.assertIsNot(product.cuts, product.step_cuts)

    def test_private_sentinel(self):
        source = """define void @scan(ptr %p) {
entry:
  br label %loop
loop:
  %q = phi ptr [ %p, %entry ], [ %next, %loop ]
  %x = load i8, ptr %q, align 1
  %stop = icmp eq i8 %x, 0
  %next = getelementptr i8, ptr %q, i64 1
  br i1 %stop, label %exit, label %loop
exit:
  ret void
}
"""
        def scan(text):
            fn, = extract.iter_functions(text)
            self.assertNotIn("StepBound", forward.solve(fn))
            return forward.sentinel_plan(fn)
        self.assertTrue(scan(source))
        for bad in (source.replace("i64 1", "i64 2"), source.replace("i64 1", "i64 0"),
                    source.replace("ptr %q, align", "ptr %p, align"),
                    source.replace("%next, %loop", "%p, %loop")):
            self.assertIsNone(scan(bad))

    def test_executed_callee(self):
        source = """define void @caller(i8 %n) {
entry:
  br label %loop
loop:
  %i = phi i8 [ %n, %entry ], [ %next, %loop ]
  call void @leaf()
  %next = add i8 %i, -1
  %more = icmp ne i8 %next, 0
  br i1 %more, label %loop, label %done
done:
  ret void
}
define void @leaf() {
entry:
  ret void
}
"""
        def propose(text):
            caller, leaf = extract.iter_functions(text)
            plan = forward.solve(caller)["CallerBound"]
            return forward.direct_plan(caller, plan, {"leaf": leaf})
        _, plan = propose(source)
        self.assertEqual(plan["calleeLimit"], 1)
        self.assertIsNone(propose(source.replace("entry:\n  ret void", "entry:\n  br label %entry")))
        self.assertIsNone(propose(source.replace("entry:\n  ret void",
                                                 "entry:\n  call void @other()\n  ret void")))

    def test_returned_value_transport(self):
        source = """define void @caller(i8 %n) {
entry:
  br label %loop
loop:
  %i = phi i8 [ %n, %entry ], [ %next, %loop ]
  %r = call i64 @leaf()
  %next = add i8 %i, -1
  %more = icmp ne i8 %next, 0
  br i1 %more, label %loop, label %done
done:
  ret void
}
define i64 @leaf() {
entry:
  ret i64 3
}
"""
        def receipt(text):
            with tempfile.TemporaryDirectory() as directory:
                work = Path(directory)
                (work / "unit.ll").write_text(text)
                result = forward.replay(work, None, work / "bounds.json", step_only=True)["Loops"]
                return result["Responding"], result["Transitive"]

        wide = source.replace("call i64", "call i128").replace("define i64", "define i128")
        wide = wide.replace("ret i64 3", "%wide = shl i128 1, 64\n  ret i128 %wide")
        # The caller's own bound survives when the transitive one is withheld.
        self.assertEqual(receipt(source), (1, 1))
        self.assertEqual(receipt(wide), (1, 0))
        self.assertEqual(receipt(source.replace("define i64", "define i32")
                                 .replace("ret i64", "ret i32")), (1, 0))
        # A discarded result has no value to transport.
        self.assertEqual(receipt(wide.replace("%r = call", "call")), (1, 1))

    def test_inductive_bound(self):
        text = """define i8 @digits(i64 %input) {
entry:
  %seed = trunc i64 %input to i8
  br label %loop
loop:
  %i = phi i8 [ %seed, %entry ], [ %q, %loop ]
  %q = udiv i8 %i, 10
  %again = icmp ne i8 %q, 0
  br i1 %again, label %loop, label %exit
exit:
  ret i8 %q
}
"""
        def search(source, visits=0):
            fn, = extract.iter_functions(source)
            return forward.search(fn, loop_visits=visits)

        plans = search(text)
        step = plans["StepBound"]
        self.assertEqual((step["limit"], step["induction"]), (15, 1))
        self.assertIn('some ("q", [3])', step["rows"])
        self.assertIn('("q", some ⟨1, 25⟩)', plans["Dispatch"]["cuts"])
        self.assertEqual(step, search(text, 1)["StepBound"])
        self.assertIn("induction", search(text.replace("udiv", "lshr").replace(", 10", ", 2"))["StepBound"])
        for changed in (text.replace(", 10", ", 1"), text.replace("icmp ne", "icmp eq"),
                        text.replace("udiv", "udiv exact"), text.replace("%q, %loop", "%seed, %loop")):
            self.assertNotIn("StepBound", search(changed))
            self.assertEqual(search(changed, 7)["StepBound"], {"visits": 7})

    def test_linear_latch(self):
        text = """
  br label %head
head:
  %i = phi i8 [ 8, %entry ], [ %next, %body ]
  br i1 %cond, label %body, label %exit
body:
  %next = sub i8 %i, 1
  %again = icmp ne i8 %next, 0
  br i1 %again, label %head, label %exit
exit:
  ret void"""

        def plan(source, visits=0):
            return forward.search(function(source), loop_visits=visits).get("StepBound")

        up = text.replace("sub i8", "add nuw i8").replace("ne i8 %next, 0", "ult i8 %next, 20")
        stride = text.replace("sub i8 %i, 1", "add i8 %i, -4").replace("ne i8 %next, 0", "ugt i8 %next, 3")
        inverted = text.replace("icmp ne", "icmp eq").replace(
            "label %head, label %exit", "label %exit, label %head")
        wrap = up.replace("nuw ", "").replace("%i, 1", "%i, 2").replace("ult i8 %next, 20", "ne i8 %next, 9")
        signed = up.replace("nuw", "nsw").replace("ult", "slt")
        self.assertIn(".signed true", plan(signed)["rows"])
        self.assertIn(".signed false", plan(signed.replace("%i, 1", "%i, -2"))["rows"])
        self.assertIsNone(plan(signed.replace("nsw ", "")))
        for source in (text, up, stride, inverted):
            step = plan(source)
            self.assertEqual((step["induction"], step["ranking"]), (1, "linear"))
            self.assertEqual(step, plan(source, 1))
            self.assertIn("Linear.verified", forward.statement(0, "fn", "StepBound", step))

        for bad in (text.replace("%next, %body", "%i, %body"),
                    text.replace("br i1 %again", "br i1 %cond"),
                    text.replace("icmp ne", "icmp eq"),
                    text.replace("sub i8 %i, 1", "sub i8 %i, 2"),
                    wrap, up.replace("br i1 %again", "br i1 %cond"),
                    up.replace("%i, 1", "%i, 0"), stride.replace("ugt", "uge"),
                    text.replace("label %head, label %exit", "label %head, label %head")):
            self.assertIsNone(plan(bad))
            self.assertEqual(plan(bad, 7), {"visits": 7})

    def test_address_demand(self):
        source = """
  br label %loop
loop:
  %i = phi i64 [ 0, %entry ], [ %next, %loop ]
  %addr = getelementptr [8 x i8], ptr %p, i64 0, i64 %i
  %value = load i8, ptr %addr
  %next = add nuw i64 %i, 1
  %more = icmp ne i8 %value, 0
  br i1 %more, label %loop, label %exit
exit:
  ret void"""
        def plan(text):
            return forward.solve(function(text)).get("StepBound")

        self.assertEqual(plan(source)["ranking"], "linear")
        for bad in (source.replace("nuw ", ""), source.replace("ptr %addr", "ptr %p"),
                    source.replace("  %value = load i8, ptr %addr",
                                   "  %q = select i1 %cond, ptr %addr, ptr %p\n"
                                   "  %value = load i8, ptr %q")):
            self.assertIsNone(plan(bad))
        split = source.replace("  %next = add nuw i64 %i, 1", "").replace(
            "  br i1 %more, label %loop, label %exit",
            "  br i1 %more, label %step, label %exit\nstep:\n"
            "  %next = add nsw i64 %i, -1\n  br label %loop").replace("%next, %loop", "%next, %step")
        self.assertIn(".signedLive false", plan(split)["rows"])
        self.assertIsNone(plan(split.replace("ptr %addr", "ptr %p")))

    def test_explicit_pointer_progress(self):
        source = """target datalayout = "e-p:64:64"
define void @walk(ptr %p) {
entry:
  br label %loop
loop:
  %cur = phi ptr [ %p, %entry ], [ %next, %loop ]
  %byte = load i8, ptr %cur
  %stop = icmp eq i8 %byte, 0
  %next = getelementptr inbounds i8, ptr %cur, i64 1
  br i1 %stop, label %done, label %loop
done:
  ret void
}
"""
        def expand(text):
            fn, = extract.iter_functions(text, expand_addresses=True)
            return fn

        fn = expand(source)
        self.assertEqual(forward.solve(fn)["StepBound"]["ranking"], "linear")
        code = forward.reduced_product.declaration(fn)
        self.assertIn("Instr.select", code)
        self.assertIn("Val.poison", code)
        for bad in (source.replace("inbounds ", ""), source.replace("i64 1", "i64 0"),
                    source.replace("i64 1", "i64 -1"), source.replace("64:64", "64:64:64:32"),
                    source.replace("load i8, ptr %cur", "load i8, ptr %p")):
            self.assertNotIn("StepBound", forward.solve(expand(bad)))
        for _, _, i in extract.instructions(fn):
            if i["op"] == "select":
                i["f"] = "%cur"
        self.assertNotIn("StepBound", forward.solve(fn))

    def test_address_expressions_and_copy_widths(self):
        body = """target datalayout = "e-p:64:64"
@g = external global i64
define void @copy(ptr %p, ptr %q) {
entry:
  %v = load <4 x i32>, ptr %p, align 4
  store <4 x i32> %v, ptr %q, align 4
  store <2 x i8> <i8 1, i8 -1>, ptr %p
  %x = load i8, ptr getelementptr inbounds (i8, ptr @g, i64 3)
  %y = add i64 1, ptrtoint (ptr @g to i64)
  ret void
}
"""
        def emit(text):
            fn, = extract.iter_functions(text, expand_addresses=True)
            return forward.reduced_product.declaration(fn)

        code = emit(body)
        self.assertFalse(extract.unresolved(code))
        self.assertEqual(code.count("Instr.load"), 3)
        self.assertEqual(code.count("Instr.store"), 3)
        self.assertIn("65281", code)
        self.assertIn("Instr.ptrtoint 64", code)
        for bad in (body.replace("load <", "load volatile <"), body.replace("e-p:", "E-p:"),
                    body.replace("store <4", "store volatile <4"),
                    body.replace("ret void", "%z = extractelement <4 x i32> %v, i32 0\n  ret void")):
            self.assertTrue(extract.unresolved(emit(bad)))

    def test_repeated_return_groups(self):
        unit = """declare void @twice() #1
declare void @once() #0
define void @f() {
entry:
  call void @once() #0
  ret void
}
attributes #0 = { nounwind }
attributes #1 = { returns_twice }
"""
        def blocked(text):
            fn, = extract.iter_functions(text)
            return extract.repeated_returns(text)(fn)

        self.assertFalse(blocked(unit))
        for bad in (unit.replace("call void @once()", "call void @twice()"),
                    unit.replace("call void @once() #0", "call void @once() #1"),
                    unit.replace("declare void @once() #0", "declare void @once()\n\n  #1"),
                    unit.replace("call void @once()", "call void %unknown()")):
            self.assertTrue(blocked(bad))

    def test_three_nested_latches(self):
        source = """
  br label %outer
outer:
  %i = phi i8 [ 0, %entry ], [ %a, %last ]
  br label %middle
middle:
  %j = phi i8 [ 0, %outer ], [ %b, %mid ]
  br label %inner
inner:
  %k = phi i8 [ 0, %middle ], [ %c, %inner ]
  %c = add nuw i8 %k, 1
  %again = icmp ne i8 %c, 6
  br i1 %again, label %inner, label %mid
mid:
  %b = add nuw i8 %j, 1
  %next = icmp ne i8 %b, 5
  br i1 %next, label %middle, label %last
last:
  %a = add nuw i8 %i, 1
  %more = icmp ne i8 %a, 4
  br i1 %more, label %outer, label %exit
exit:
  ret void"""
        plan = forward.solve(function(source))["StepBound"]
        self.assertEqual((plan["ranking"], plan["induction"]), ("lexicographic", 3))
        self.assertRegex(plan["rows"], r'\[⟨\d+, "i", 8, 0, 0⟩, ⟨\d+, "j", 8, 0, 0⟩\]')
        for bad in (source.replace("%b, %mid", "%j, %mid"),
                    source.replace("%c, %inner", "%k, %inner")):
            self.assertNotIn("StepBound", forward.solve(function(bad)))

    def test_linear_self_loop(self):
        text = """
  br label %loop
loop:
  %i = phi i64 [ 0, %entry ], [ %next, %loop ]
  %next = add nuw i64 %i, 8
  %done = icmp eq i64 %next, %n
  br i1 %done, label %exit, label %loop
exit:
  ret void"""
        step = forward.solve(function(text))["StepBound"]
        self.assertEqual(step["induction"], 1)
        self.assertIn('"next", 64, 0, 1', step["rows"])
        self.assertNotIn("StepBound", forward.solve(function(text.replace("nuw ", ""))))

    def test_nested_and_strided_bounds(self):
        pointer = """
  br label %loop
loop:
  %cur = phi ptr [ %p, %entry ], [ %next, %loop ]
  %next = getelementptr i8, ptr %cur, i64 1
  %off = ptrtoint ptr %cur to i64
  %more = icmp ult i64 %off, %n
  br i1 %more, label %loop, label %exit
exit:
  ret void"""
        nested = """
  br label %outer
outer:
  %i = phi i8 [ 0, %entry ], [ %inc, %latch ]
  br label %inner
inner:
  %j = phi i8 [ 4, %outer ], [ %dec, %inner ]
  %dec = sub i8 %j, 1
  %again = icmp ne i8 %dec, 0
  br i1 %again, label %inner, label %latch
latch:
  %inc = add nuw i8 %i, 1
  %more = icmp ult i8 %inc, 8
  br i1 %more, label %outer, label %exit
exit:
  ret void"""
        bits = """
  br label %loop
loop:
  %x = phi i64 [ %n, %entry ], [ %next, %loop ]
  %dec = add i64 %x, -1
  %next = and i64 %dec, %x
  %more = icmp ne i64 %next, 0
  br i1 %more, label %loop, label %exit
exit:
  ret void"""

        def step(body):
            return forward.solve(function(body), loop_visits=0).get("StepBound")

        self.assertEqual(step(nested)["ranking"], "lexicographic")
        self.assertEqual(step(nested)["induction"], 2)
        for bad in (nested.replace("%inc, %latch", "%i, %latch"),
                    nested.replace("%dec, %inner", "%j, %inner"),
                    nested.replace("sub i8 %j, 1", "sub i8 %j, 0"),
                    nested.replace("i8 [ 4,", "i8 [ 3,").replace("sub i8 %j, 1", "sub i8 %j, 2")):
            self.assertTrue(forward.cyclic(function(bad)))
            self.assertIsNone(step(bad))

        self.assertEqual(step(pointer)["induction"], 1)
        stride = pointer.replace("i64 1", "i64 4").replace("%off, %n", "%off, 1024")
        self.assertEqual(step(stride)["induction"], 1)
        self.assertEqual(step(bits)["induction"], 1)
        for bad in (stride.replace("1024", "-1"), pointer.replace("i64 1", "i64 0"),
                    pointer.replace("ptrtoint ptr %cur", "ptrtoint ptr %p"),
                    pointer.replace("ptrtoint ptr %cur to i64", "load i64, ptr %cur"),
                    bits.replace("and i64 %dec", "and i64 %x")):
            self.assertIsNone(step(bad))

        guarded = bits.replace("%next = and i64 %dec, %x", "%next = sub i64 %x, 4")
        guarded = guarded.replace("ne i64 %next, 0", "sgt i64 %next, 3")
        self.assertEqual(step(guarded)["induction"], 1)
        self.assertIsNone(step(guarded.replace("sgt", "sge")))

    def test_caller_budget(self):
        body = """
  br label %loop
loop:
  %x = phi i64 [ %n, %entry ], [ %next, %loop ]
  %next = lshr i64 %x, 1
  %v = call i64 @consume(i64 %x)
  %again = icmp ne i64 %next, 0
  br i1 %again, label %loop, label %exit
exit:
  ret void"""
        plans = forward.solve(function(body))
        self.assertEqual(set(plans), {"CallerBound"})
        proof = forward.statement(0, "fn", "CallerBound", plans["CallerBound"])
        self.assertIn("Linear.responding_sound", proof)
        for bad in (body.replace("@consume", "%p"), body.replace("%next, %loop", "%v, %loop"),
                    body.replace("%next, 0", "%v, 0"), body.replace("lshr i64 %x, 1", "lshr i64 %x, 0")):
            self.assertTrue(forward.cyclic(function(bad)))
            self.assertFalse(forward.solve(function(bad)))
        self.assertFalse(forward.cyclic(function("  ret void")))

    def test_phi_retry(self):
        body = """
  br label %head
head:
  %i = phi i8 [ 0, %entry ], [ %inc, %body ]
  %again = icmp ult i8 %i, 31
  br i1 %again, label %body, label %exit
body:
  %inc = add nuw i8 %i, 1
  br label %head
exit:
  ret void"""
        plans = forward.search(function(body))
        self.assertIn("cuts", plans["Dispatch"])
        self.assertEqual(plans["StepBound"]["ranking"], "linear")
        bad = body.replace("%inc, %body", "poison, %body")
        self.assertNotIn("Dispatch", forward.search(function(bad)))

    def test_distance_to_derived_end(self):
        body = """
  %end = getelementptr i8, ptr %p, i64 %n
  br label %head
head:
  %cur = phi ptr [ %p, %entry ], [ %next, %body ]
  %done = icmp eq ptr %cur, %end
  br i1 %done, label %exit, label %body
body:
  %next = getelementptr i8, ptr %cur, i64 1
  br label %head
exit:
  ret void"""
        def plan(source):
            return forward.solve(function(source), loop_visits=0).get("StepBound")

        self.assertEqual(plan(body)["ranking"], "pointer-distance")
        inverted = body.replace("icmp eq", "icmp ne").replace(
            "label %exit, label %body", "label %body, label %exit")
        self.assertEqual(plan(inverted)["ranking"], "pointer-distance")
        for bad in (body.replace("i64 1", "i64 2"),  # odd lengths may never be hit
                    body.replace("i64 1", "i64 0"),
                    body.replace("ptr %p, i64 %n", "ptr null, i64 %n"),
                    body.replace("ptr %cur, i64 1", "ptr %p, i64 1"),
                    body.replace("icmp eq", "icmp ult"),
                    body.replace("%next, %body", "%cur, %body")):
            self.assertIsNone(plan(bad))

    def test_narrow_index_width_earns_no_receipt(self):
        # A 32-bit index drops the high half of 2**32: the end equals the start.
        source = """target datalayout = "{}"
define void @run(ptr %p) {{
entry:
  %end = getelementptr i8, ptr %p, i64 4294967296
  br label %head
head:
  %cur = phi ptr [ %p, %entry ], [ %next, %body ]
  %done = icmp eq ptr %cur, %end
  br i1 %done, label %exit, label %body
body:
  %next = getelementptr i8, ptr %cur, i64 1
  br label %head
exit:
  ret void
}}
"""
        wide, narrow = "e-p:64:64:64:64", "e-p:64:64:64:32"

        def receipts(layout):
            with tempfile.TemporaryDirectory(dir=ROOT / ".lake") as temp:
                work = Path(temp)
                (work / "ir").mkdir()
                (work / "ir/input.ll").write_text(source.format(layout))
                return [row["plans"] for _, row in forward.candidates(
                    work, None, {"total": 0, "cyclic": 0}, step_only=True)]

        # Both orders: one module's layout must not reach the next.
        for layouts in ((wide, narrow, wide), (narrow, wide, narrow)):
            for layout in layouts:
                plans = receipts(layout)
                if layout == narrow:
                    self.assertEqual(plans, [])
                else:
                    self.assertEqual(plans[0]["StepBound"]["ranking"], "pointer-distance")

    def test_diamond_and_preupdate_guard(self):
        body = DIAMOND

        def plan(source):
            return forward.solve(function(source), loop_visits=0).get("StepBound")

        self.assertEqual(plan(body)["ranking"], "linear")
        bypass = body.replace("right:\n  br label %join", "right:\n  br label %head")
        bypass = bypass.replace("[ %next, %join ]", "[ %next, %join ], [ %i, %right ]")
        wrapped = body.replace("sub i8 %i, 1", "sub i8 %i, 2")
        selected = body.replace("  br i1 %more,", "  %go = select i1 %cond, i1 %more, i1 false\n  br i1 %go,")
        self.assertEqual(plan(selected)["ranking"], "linear")
        conjunction = selected.replace("br i1 %go,",
                                       "%ok = and i1 %cond, %go\n  br i1 %ok,")
        self.assertEqual(plan(conjunction)["ranking"], "linear")
        self.assertIsNone(plan(conjunction.replace("and i1", "or i1")))
        disjunction = body.replace("icmp ne", "icmp eq").replace(
            "br i1 %more, label %fork, label %exit",
            "%ok = or i1 %cond, %more\n  br i1 %ok, label %exit, label %fork")
        self.assertEqual(plan(disjunction)["ranking"], "linear")
        self.assertIsNone(plan(disjunction.replace("or i1", "and i1")))
        rising = body.replace("sub i8", "add nuw i8")
        self.assertIn(".live", plan(rising)["rows"])
        self.assertIsNone(plan(rising.replace("nuw ", "").replace("%i, 1", "%i, 2")))
        for bad in (bypass, wrapped, selected.replace("i1 false", "i1 true"),
                    body.replace("icmp ne", "icmp eq")):
            self.assertIsNone(plan(bad))

        switch = body.replace("br i1 %cond, label %left, label %right",
                              "switch i8 %i, label %right [ i8 1, label %left ]")
        self.assertEqual(plan(switch)["ranking"], "linear")
        self.assertIsNone(plan(switch.replace("label %right [", "label %fork [")))

    def test_cycle_locality(self):
        body = DIAMOND
        outside = function("  call void @visit()\n" + body)
        inside = function(body.replace("left:", "left:\n  call void @visit()"))
        for fn in (inside, outside):
            self.assertEqual(set(forward.solve(fn)), {"CallerBound"})
        self.assertIsNotNone(forward.local_cycles(outside))
        self.assertIsNone(forward.local_cycles(inside))

    def test_back_edge_changes_order(self):
        body = """
  br label %loop
loop:
  %r = load i64, ptr %p
  store i64 %n, ptr %p
  br i1 %cond, label %loop, label %exit
exit:
  ret void"""
        plan = forward.solve(function(body))
        self.assertEqual(set(plan), {"DefinedStores", "Dispatch"})
        single = forward.solve(function(body.replace("br i1 %cond, label %loop,", "br")))
        self.assertIn("AccessOrder", single)
        self.assertEqual(single["StepBound"][1], 5)

    def test_join(self):
        body = """
  br i1 %cond, label %write, label %read
write:
  store i64 7, ptr %p
  br label %read
read:
  %r = load i64, ptr %p
  ret void"""
        plan = forward.solve(function(body))
        self.assertNotIn("AccessOrder", plan)
        self.assertEqual(plan["StepBound"][1], 5)
        self.assertNotIn("DefinedStores", forward.solve(function(body.replace("i64 7", "i64 poison"))))

    def test_gep_store_sources_are_not_dispatch_facts(self):
        body = """
  br i1 %cond, label %make, label %exit
write:
  %v = select i1 %cond, ptr %q, ptr null
  store ptr %v, ptr %p
  br label %exit
make:
  %q = getelementptr i8, ptr %p, i64 %n
  br label %write
exit:
  ret void"""
        plan = forward.solve(function(body))
        self.assertIn("q", plan["DefinedStores"])
        self.assertIn("v", plan["DefinedStores"])
        self.assertNotIn("q", dict(plan["Dispatch"])["write"])
        for operands in ("ptr poison, i64 %n", "ptr %p, i64 poison"):
            bad = body.replace("ptr %p, i64 %n", operands)
            self.assertNotIn("DefinedStores", forward.solve(function(bad)))

    def test_external_is_not_a_summary(self):
        body = "  %x = call i64 @unknown(i64 %n)\n  ret void"
        self.assertFalse(forward.solve(function(body)))
        self.assertIn("StepBound", forward.solve(function(body.replace("@unknown", "@llvm.bswap.i64"))))

    def test_lifetime_markers_are_local(self):
        body = ("  call void @llvm.lifetime.start.p0(i64 8, ptr %p)\n"
                "  call void @llvm.lifetime.end.p0(i64 8, ptr %p)\n  ret void")
        self.assertIn("StepBound", forward.solve(function(body)))
        # A marker has no result, so it never enters store definitions.
        self.assertEqual(forward.store_definitions(function(body)), [])

    def test_scalar_overloads(self):
        call = dict(op="call", callee="llvm.bswap.i32", indirect=False)
        for op in ("ctlz", "cttz", "ctpop", "bitreverse", "bswap", "fshl", "fshr",
                   "umin", "umax", "smin", "smax", "abs",
                   "uadd.sat", "usub.sat", "sadd.sat", "ssub.sat"):
            self.assertTrue(forward.intrinsic(call | dict(callee=f"llvm.{op}.i32")))
        for name in ("llvm.bswap.i8", "llvm.ctpop.i0", "llvm.abs.i032", "llvm.ctpop.v4i32",
                     "llvm.fshl.i32.extra", "llvm.uadd.with.overflow.i32", "external"):
            self.assertFalse(forward.intrinsic(call | dict(callee=name)))
        self.assertFalse(forward.intrinsic(call | dict(indirect=True)))
        self.assertFalse(forward.intrinsic(call | dict(checked=True)))
        self.assertFalse(forward.intrinsic(call | dict(op="invoke")))

    def test_lifetime_markers_are_internal(self):
        call = dict(op="call", callee="llvm.lifetime.start.p0", indirect=False)
        self.assertTrue(forward.intrinsic(call))
        self.assertTrue(forward.intrinsic(call | dict(callee="llvm.lifetime.end.p0")))
        self.assertTrue(forward.intrinsic(call | dict(callee="llvm.lifetime.start.p0.i64")))
        self.assertFalse(forward.intrinsic(call | dict(callee="llvm.lifetime.begin.p0")))
        self.assertFalse(forward.intrinsic(call | dict(indirect=True)))
        self.assertFalse(forward.intrinsic(call | dict(checked=True)))
        fn = function("  call void @llvm.lifetime.start.p0(i64 8, ptr %p)\n"
                      "  %x = call i64 @llvm.bswap.i64(i64 %n)\n  ret void")
        self.assertIn("StepBound", forward.solve(fn))
        # A marker has no result, so it is not a store definition.
        self.assertEqual([ins["callee"] for ins in forward.store_definitions(fn)],
                         ["llvm.bswap.i64"])

    def test_scalar_access_order(self):
        load = "  %v = load i64, ptr %p"
        call = "  %x = call i64 @llvm.bswap.i64(i64 %n)"
        store = "  store i64 %n, ptr %p"
        def plan(*body):
            return forward.solve(function("\n".join((*body, "  ret void"))))
        self.assertEqual(set(plan(load, call, store)), {"AccessOrder", "StepBound"})
        self.assertNotIn("AccessOrder", plan(store, call, load))
        self.assertFalse(plan(load, call.replace("@llvm.bswap.i64", "@external"), store))
        checked = "  %pair = call { i64, i1 } @llvm.uadd.with.overflow.i64(i64 %n, i64 1)"
        self.assertEqual(set(plan(load, checked, store)), {"StepBound"})

    def test_integral_cast(self):
        body = "  %a = ptrtoint ptr %p to i32\n  ret void"
        def emit(layout):
            return extract.emit_insn(function(body, layout)["blocks"][0][1][0])
        self.assertIn("Instr.ptrtoint 32", emit("e-p:64:64"))
        for layout in ("e-p:32:32", "e-p:64:64-ni:0"):
            self.assertIn("Instr.extram", emit(layout))

    def test_outer_stride(self):
        body = """  %a = getelementptr %pair, ptr %p, i64 2, i32 1
  %b = getelementptr %pair, ptr %p, i64 %n
  ret void"""
        a, b, _ = function(body)["blocks"][0][1]
        self.assertEqual(a["byte_offset"], 40)
        self.assertIn("Ty.arr 16 (Ty.i 8)", extract.emit_insn(b))
        for ins in function(body, "e-p:64:64:64:32")["blocks"][0][1][:2]:
            self.assertIn("Instr.extram", extract.emit_insn(ins))
        special = body.replace(", ptr %p,", ", ptr addrspace(1) %p,")
        for ins in function(special, "e-p:64:64-p1:32:32")["blocks"][0][1][:2]:
            self.assertIn("Instr.extram", extract.emit_insn(ins))


if __name__ == "__main__":
    unittest.main()
