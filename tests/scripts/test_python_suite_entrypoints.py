"""Guard against CI-listed Python unittest suites that run zero tests.

A suite invoked as ``python3 tests/...`` without an
``if __name__ == "__main__": unittest.main()`` guard exits 0 having
executed nothing, so a broken or deleted test body passes silently.
Every CI-listed file that uses unittest must carry the guard, and
discovery over it must report a positive test count.
"""

import importlib.util
import re
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
CI_YML = ROOT / ".github" / "workflows" / "ci.yml"
GUARD = re.compile(r"""if\s+__name__\s*==\s*['"]__main__['"]:""")


def ci_python_tests():
    """Tests/ paths invoked as ``python3 <path>`` in CI, de-duplicated."""
    seen = []
    for path in re.findall(r"python3\s+(tests/[^\s]+)", CI_YML.read_text()):
        if path not in seen:
            seen.append(path)
    return seen


def unittest_suites(paths):
    """CI-listed paths that are unittest suites (not assert-script drivers)."""
    suites = []
    for path in paths:
        file = ROOT / path
        if file.is_file():
            text = file.read_text()
            if "unittest" in text and "TestCase" in text:
                suites.append(path)
    return suites


def discover_count(path):
    spec = importlib.util.spec_from_file_location("ci_suite", ROOT / path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return unittest.TestLoader().loadTestsFromModule(module).countTestCases()


class CiPythonSuiteEntryPoints(unittest.TestCase):
    def test_ci_unittest_suites_have_entry_point_guards(self):
        for path in unittest_suites(ci_python_tests()):
            with self.subTest(path=path):
                self.assertRegex(
                    (ROOT / path).read_text(), GUARD,
                    f"{path} is invoked as `python3 {path}` but has no "
                    "__main__ guard, so it exits 0 running zero tests")

    def test_ci_unittest_suites_discover_positive_test_counts(self):
        for path in unittest_suites(ci_python_tests()):
            with self.subTest(path=path):
                self.assertGreater(
                    discover_count(path), 0,
                    f"{path} discovers zero tests under unittest")


if __name__ == "__main__":
    unittest.main()
