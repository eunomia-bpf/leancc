import re
import unittest
from pathlib import Path

from scripts.run_lean_tests import workers

ROOT = Path(__file__).resolve().parents[2]
# Negative Lean suites run once through scripts/run_lean_tests.py discovery;
# a per-file CI invocation would elaborate the same file twice (#1584).
NEGATIVE_LEAN = re.compile(
    r"lake env lean[^\n]*tests/(?:llvm|resource)/Negative[\w]*\.lean")


class NegativeLeanSingleExecutionTest(unittest.TestCase):
    def test_ci_does_not_repeat_negative_lean_suites(self):
        ci = (ROOT / ".github/workflows/ci.yml").read_text()
        self.assertIn("python3 scripts/run_lean_tests.py", ci)
        self.assertEqual([], NEGATIVE_LEAN.findall(ci))

    def test_every_negative_lean_suite_is_discovered(self):
        found = {str(p.relative_to(ROOT)) for p in (ROOT / "tests").rglob("*.lean")}
        negatives = {
            str(p.relative_to(ROOT))
            for p in (ROOT / "tests" / "llvm").glob("Negative*.lean")
        } | {
            str(p.relative_to(ROOT))
            for p in (ROOT / "tests" / "resource").glob("Negative*.lean")
        }
        self.assertTrue(negatives)
        self.assertLessEqual(negatives, found)


class WorkersTest(unittest.TestCase):
    def test_caps_jobs(self):
        gib = 2**30
        for memory, jobs in [(4, 1), (6, 1), (8, 2), (9, 3), (16, 4), (128, 4)]:
            self.assertEqual(workers(64, memory * gib), jobs, memory)
        self.assertEqual(workers(1, 128 * gib), 1)

if __name__ == "__main__":
    unittest.main()
