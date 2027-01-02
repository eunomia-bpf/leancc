"""Translated output certificate and optional replay of the upstream images."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import console


class ConsoleTest(unittest.TestCase):
    def test_fragment_resume(self):
        listing = ("  100:\t90\tnop\n"
                   "  101:\t48 89 f0\tmov %rsi,%rax\n"
                   "  104:\t4c 8b 44 24 08\tmov 0x8(%rsp),%r8\n"
                   "  109:\t0f 05\tsyscall\n")
        with patch.object(console, "run") as run:
            run.return_value.stdout = listing
            out = console.fragment("provider", "entry", 0x210B)
            self.assertEqual(out["pc"], 0x101)
            self.assertEqual(out["bias"], 0x2000)
            self.assertEqual(out["resume"], 0x210B)
            self.assertEqual(out["chunks"], [[72, 137, 240], [76, 139, 68, 36, 8], [15, 5]])
            with self.assertRaises(ValueError):
                console.fragment("provider", "entry", 0x10A)
            run.return_value.stdout = listing.replace("mov", "add")
            with self.assertRaises(ValueError):
                console.fragment("provider", "entry", 0x210B)

    def test_return_edges(self):
        listing = ("  100:\tc3\tret\n"
                   "  101:\t90\tnop\n"
                   "  110:\te8 eb 00 00 00\tcall 200 <finish>\n"
                   "  1fe:\t89 ff\tmov %edi,%edi\n")
        with patch.object(console, "run") as run:
            run.return_value.stdout = listing
            code = console.instructions("provider")
        caller = {0x110: code[0x110]}
        callee = {0x1fe: code[0x1fe]}
        self.assertEqual(console.return_edges(code, caller, callee, 0x2100, 0x200, 0x2000),
                         [(0x2100, [195]), (0x2110, [232, 235, 0, 0, 0])])
        # RET is not a fallthrough. A direct search cannot recover stack data.
        with self.assertRaisesRegex(ValueError, "no direct route"):
            console.route(code, 0x100, 0x101, 0x2000)
        with self.assertRaisesRegex(ValueError, "missing resumed"):
            console.return_edges(code, caller, callee, 0x2102, 0x200, 0x2000)
        with self.assertRaisesRegex(ValueError, "missing transfer"):
            console.return_edges(code, caller, callee, 0x2100, 0x101, 0x2000)
        with self.assertRaisesRegex(ValueError, "missing transfer"):
            console.return_edges(code, {}, {}, 0x2100, 0x200, 0x2000)
        self.assertEqual(console.return_edges(code, {}, callee, 0x2100, 0x200, 0x2000)[1],
                         (0x21fe, [137, 255]))

    def test_client_path(self):
        app = ("  100:\t6a 01\tpush $0x1\n"
               "  102:\t5f\tpop %rdi\n"
               "  103:\te8 f8 00 00 00\tcall 200 <wrap>\n")
        code = app + ("  200:\te8 fb 00 00 00\tcall 300 <write@plt>\n"
                      "  300:\tff 25 00 00 00 00\tjmp *0x0(%rip)\n")
        with patch.object(console, "run") as run:
            run.return_value.stdout = code
            whole = console.instructions("client")
            run.return_value.stdout = app
            main = console.instructions("client", "echo_main")
        self.assertEqual([pc for pc, _ in console.client_path(whole, main)],
                         [0x100, 0x102, 0x103, 0x200, 0x300])
        # The descriptor must be set by an adjacent push and pop.
        with self.assertRaises(ValueError):
            console.client_path(whole, {pc: main[pc] for pc in (0x102, 0x103)})

    def test_status_path(self):
        listing = ("  100:\te8 00 00 00 00\tcall 300 <full_write>\n"
                   "  105:\t4c 39 f8\tcmp %r15,%rax\n"
                   "  108:\t74 05\tje 10f <entry+0xf>\n"
                   "  10a:\te8 00 00 00 00\tcall 400 <report>\n"
                   "  10f:\t31 ed\txor %ebp,%ebp\n"
                   "  111:\te8 00 00 00 00\tcall 500 <free@plt>\n")
        with patch.object(console, "run") as run:
            run.return_value.stdout = listing
            app = console.instructions("client")
        self.assertEqual([pc for pc, _ in console.status_path(app)], [0x105, 0x108, 0x10f])
        with self.assertRaisesRegex(ValueError, "no status comparison"):
            console.status_path({pc: app[pc] for pc in (0x100, 0x105)})

    def test_handler_frame(self):
        names = (["endbr64", "swapgs", "mov", "mov", "push", "push", "xor", "call", "test", "je",
                  "pop", "pop", "mov", "mov", "push", "push", "pop", "pop"])
        code = {0x100 + i: (bytes([i]), [name]) for i, name in enumerate(names)}
        frame = console.handler_frame(code)
        self.assertEqual([frame["store"], frame["load"]], [(0x102, [2]), (0x103, [3])])
        self.assertEqual([pc for pc, _ in frame["pushes"]], [0x104, 0x105])
        self.assertEqual([frame["test"][0], frame["branch"][0]], [0x108, 0x109])
        self.assertEqual([pc for pc, _ in frame["pops"]], [0x10a, 0x10b])
        self.assertEqual([pc for pc, _ in frame["tail"]], list(range(0x10c, 0x112)))
        for bad in ({**code, 0x101: (b"\x90", ["nop"])},
                    {pc: row for pc, row in code.items() if pc != 0x111},
                    {**code, 0x108: (b"\x90", ["nop"])},
                    {**code, 0x10a: (b"\x90", ["nop"]), 0x10b: (b"\x90", ["nop"])}):
            with self.assertRaises(ValueError):
                console.handler_frame(bad)

    def test_handler_layout(self):
        # The last segment has zero-filled space beyond its file bytes.
        loads = [(1, 0x8000, 0x1000, 9, 9, 5), (10, 0x9000, 0x2000, 1, 0x100, 6)]
        raw = bytes.fromhex("00 90 f3 0f 1e fa 90 48 0f 07 00")
        self.assertEqual(console.handler_layout(raw, loads, 0x8001, 8, 12),
                         dict(segment=0, va=0x8000, pa=0x1000, limit=0x210c,
                              scratch=0x2100, entry=0x8001, leave=0x8006))
        for entry, size in ((0x8000, 9), (0x8001, 7), (0x8001, 9), (0x9000, 1)):
            with self.subTest(entry=entry, size=size), self.assertRaises(ValueError):
                console.handler_layout(raw, loads, entry, size, 12)

    def test_handler_rejects_ambiguous_return_and_wrap(self):
        raw = bytes.fromhex("f3 0f 1e fa 48 0f 07 48 0f 07")
        loads = [(0, 2**64 - len(raw), 0x1000, len(raw), len(raw), 5)]
        with self.assertRaisesRegex(ValueError, "one SYSRETQ"):
            console.handler_layout(raw, loads, loads[0][1], len(raw), 12)
        with self.assertRaisesRegex(ValueError, "wraps"):
            console.handler_layout(raw, loads, loads[0][1], 7, 12)

    def test_dispatcher_cuts(self):
        """A save, a body with one service jump and one followed exit call."""
        text = {
            0x10: ("50", "push %rax"), 0x11: ("e8", "call 100"), 0x12: ("84", "test %al,%al"),
            0x100: ("48", "mov %rdi,%rbx"), 0x101: ("65", "mov %gs:0x9000,%r14"),
            0x102: ("4d", "mov 0x8(%r14),%r15"), 0x103: ("e8", "call 200"),
            0x104: ("e8", "call 300"), 0x105: ("c3", "ret"),
            0x200: ("83", "cmp $0x1,%esi"), 0x201: ("74", "je 210"), 0x210: ("e9", "jmp 400"),
            0x300: ("f6", "testb $0x40,0xffffffff816a2bb5"), 0x301: ("75", "jne 500"),
            0x302: ("c3", "ret"),
            0x500: ("65", "mov %gs:0x10(%rip),%rsp # 9100"),
        }
        code = {pc: (bytes.fromhex(raw), asm.split()) for pc, (raw, asm) in text.items()}
        frame = dict(pushes=[(0x10, [0x50])], test=(0x12, [0x84]),
                     tail=[(0x4ff, []), (0x500, [])])
        body = console.dispatcher(code.__getitem__, frame, 1, 0x400)
        self.assertEqual([[pc for pc, _ in body[k]] for k in ("setup", "route", "leave")],
                         [[0x11], [0x100, 0x101, 0x102, 0x103, 0x200, 0x201, 0x210],
                          [0x104, 0x300, 0x301, 0x302, 0x105]])
        self.assertEqual(body["service"], 0x400)
        # A byte test of an absolute word states only the tested bit.
        word = 0xffffffff816a2bb5
        self.assertEqual(body["data"], [(f".gs {0x9000}", None), (f".via {0x9000} 8", 0),
                                        (f".abs {word}", None), (f".gs {0x9100}", None)])
        self.assertIn((f".part (.cell (.abs {word})) 0 .b", 0x40), body["zero"])
        with self.assertRaisesRegex(ValueError, "before the test"):
            console.dispatcher(code.__getitem__, {**frame, "test": (0x11, [])}, 1, 0x400)

    def reject_tampered(self, inputs, report, work):
        """Change the observed payload, or one decoded instruction of a copied
        image. Lean must reject each replay at the matching obligation."""
        evidence, host = report["evidence"], report["host"]
        body, handler = evidence["dispatcher"], evidence["handler"]
        payload, ips = host["stdout"].encode(), host["resume_ips"]
        failures = []

        def check(directory, proof):
            env = dict(os.environ, LEAN_PATH=os.pathsep.join(
                filter(None, (str(directory), os.environ.get("LEAN_PATH")))))
            result = subprocess.run(["lake", "env", "lean", "-j1", "-DwarningAsError=true", proof],
                                    cwd=console.ROOT, env=env, capture_output=True, text=True)
            failures.append((result.returncode, result.stdout + result.stderr))

        def at(cuts, old):
            pc, = [pc for pc, raw in cuts if bytes(raw).hex() == old]
            return pc

        saved = r"handler\.Checked\s+is false"
        dispatched = r"dispatch\.Checked handler invocation\.number\s+is false"
        finish = evidence["finish"]
        # The landing instruction before the exit work's return, the body's
        # last but one RET.
        returns = [i for i, (_, raw) in enumerate(body["leave"]) if raw == [0xc3]]
        landing = body["leave"][returns[-2] - 1][0]
        # name, input, virtual address, old bytes, new bytes, observed payload, diagnostic
        status = evidence["status_cuts"]
        compared = r"StatusChecked statusCuts\s+is false"
        cases = [
            # The comparison after the write wrapper returns: its branch, its
            # operand and the condition which sets the status.
            ("status branch", 0, at(status, "740c"), "740c", "750c", payload, compared),
            ("status operand", 0, at(status, "4d39fe"), "4d39fe", "4939de", payload, compared),
            ("status condition", 0, at(status, "400f95c5"), "400f95c5", "400f94c5",
             payload, compared),
            ("payload byte", None, None, "", "", b"j" + payload[1:], r"invocation\.payload ="),
            # The byte count is stored beside the saved result slot.
            ("service count", 2, at(body["leave"], "48894350"), "48894350", "48894348",
             payload, dispatched),
            # The body reports failure to the exit code.
            ("return status byte", 2, at(body["leave"], "89c8"), "89c8", "31c0",
             payload, dispatched),
            # The restore before SYSRET reloads R15 into R14.
            ("register restore", 2, at(handler["pops"], "415f"), "415f", "415e", payload, saved),
            # The exit work loses the saved-frame pointer.
            ("exit work", 2, landing, "f30f1efa", "31db9090", payload, dispatched),
            # The exit stub loads its number over the status register.
            ("exit status", 1, finish["pc"], "b8e7000000", "bfe7000000", payload, r"rdi = a\.isa\.regs\.get X86\.GPR\.rdi"),
        ]
        for name, which, pc, old, new, observed, diagnostic in cases:
            files = list(inputs)
            if which is not None:
                data = inputs[which].read_bytes()
                _, loads, _ = console.translated.layout(data)
                offset, = [off + pc - va for off, va, _, size, _, _ in loads
                           if va <= pc < va + size]
                self.assertEqual(data[offset:offset + len(old) // 2].hex(), old)
                files[which] = work / f"tampered-{inputs[which].name}"
                files[which].write_bytes(
                    data[:offset] + bytes.fromhex(new) + data[offset + len(new) // 2:])
            directory = work / name.replace(" ", "-")
            directory.mkdir()
            with self.subTest(tampered=name), patch.object(
                    console.translated, "check_proof", check), patch.object(
                    console, "capture", return_value=(observed, ips)):
                console.replay(*files, directory)
                status, output = failures[-1]
                self.assertNotEqual(status, 0, name)
                self.assertRegex(output, diagnostic)
            if which is not None:
                files[which].unlink()

    def test_upstream_console(self):
        names = ("BUSYBOX", "MUSL_LIBC", "VMLINUX", "BUSYBOX_IR")
        if not all(os.environ.get(name) for name in names):
            self.skipTest("set " + ", ".join(names) + " to replay the three images")
        inputs = [Path(os.environ[name]).resolve() for name in names]
        with tempfile.TemporaryDirectory() as tmp:
            report = console.replay(*inputs, Path(tmp))
            self.reject_tampered(inputs, report, Path(tmp))
        evidence = report["evidence"]
        self.assertEqual(report["host"]["stdout"], "hello world\n")
        self.assertEqual(report["tiers"]["ClosedForProperty"], 0)
        self.assertEqual(report["tiers"]["ConditionallyMachineVerified"], 1)
        setup = evidence["setup_cuts"]
        self.assertEqual(report["client"]["instructions"], len(setup))
        self.assertEqual(report["client"]["descriptor"], "kernel checked")
        self.assertEqual(report["client"]["runtime_path"], "conditional")
        cuts = evidence["wrapper_cuts"]
        self.assertEqual(cuts[0][0], evidence["output"]["bias"] + evidence["relocation"]["pc"])
        self.assertEqual(report["wrapper"]["instructions"], len(cuts))
        self.assertEqual(report["wrapper"]["runtime_path"], "conditional")
        resumed, transfer = evidence["return_edges"]
        self.assertEqual(resumed[0], evidence["output"]["resume"])
        self.assertTrue(resumed[1] and transfer[1])
        self.assertEqual(report["continuation"]["middle"], "conditional")
        self.assertEqual(report["continuation"]["status"], "kernel checked")
        self.assertEqual(len(evidence["status_cuts"]), 7)
        handler = evidence["handler"]
        self.assertEqual(report["handler"], dict(saved=len(handler["pushes"]),
                                                restored=len(handler["pops"]) + 2,
                                                registers="kernel checked",
                                                body="kernel checked"))
        body = evidence["dispatcher"]
        self.assertEqual(report["dispatcher"], dict(
            instructions=sum(len(body[k]) for k in ("setup", "route", "leave")),
            result_slot="kernel checked", services="conditional",
            exit_work="kernel checked on linked bytes", quiet_state="conditional"))
        layout = evidence["layout"]
        self.assertEqual(layout["limit"] - layout["scratch"], len(report["host"]["stdout"]))
        self.assertLessEqual(layout["va"], layout["entry"])
        self.assertLessEqual(layout["entry"] + 4, layout["leave"])
        self.assertLessEqual(layout["pa"] + layout["leave"] - layout["va"] + 3, layout["scratch"])
        self.assertEqual(evidence["output"]["bias"], evidence["finish"]["bias"])
        for name, ip in zip(("output", "finish"), report["host"]["resume_ips"], strict=True):
            fragment = evidence[name]
            self.assertEqual(fragment["resume"], ip)
            self.assertEqual(fragment["bias"] + fragment["pc"] +
                             sum(map(len, fragment["chunks"])), ip)
