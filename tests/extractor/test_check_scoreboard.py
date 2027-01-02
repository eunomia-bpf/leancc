"""Tests for scripts/check_scoreboard.py."""
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
import check_scoreboard as cs

HEADER = ("| Property and unit | Extracted | LocallyCertified | "
          "ConditionallyMachineVerified | ClosedForProperty |")
SEPARATOR = "| --- | ---: | ---: | ---: | ---: |"


def table(*rows):
    return "\n".join([HEADER, SEPARATOR, *rows]) + "\n"


class ParseNumber(unittest.TestCase):
    def test_plain_and_comma_numbers(self):
        self.assertEqual(cs.parse_number("16,979"), 16979)
        self.assertEqual(cs.parse_number("0"), 0)
        self.assertEqual(cs.parse_number(" 414 "), 414)

    def test_linked_cell_uses_leading_number(self):
        self.assertEqual(cs.parse_number("[32 guarded](ssa-counter-return.md)"), 32)

    def test_rejects_non_numbers(self):
        for bad in ("n/a", "-1", "1.5", "", "1,23x"):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                cs.parse_number(bad)


class CheckRows(unittest.TestCase):
    def test_good_rows_parse(self):
        rows, errors = cs.check_rows(table(
            "| [Preemption balance](../x.toml), functions | 16,979 | 3,402 | 3,402 | [32 guarded](y.md) |",
            "| Equal counts | 5 | 5 | 5 | 5 |",
            "| Zeros | 0 | 0 | 0 | 0 |",
        ))
        self.assertEqual(errors, [])
        self.assertEqual(len(rows), 3)
        self.assertEqual(rows[0]["ClosedForProperty"], 32)

    def test_each_monotonic_boundary(self):
        for row in (
            "| Bad | 1 | 2 | 2 | 2 |",   # Extracted < LocallyCertified
            "| Bad | 5 | 4 | 5 | 0 |",   # LocallyCertified < Conditionally...
            "| Bad | 5 | 4 | 3 | 4 |",   # Conditionally... < ClosedForProperty
        ):
            with self.subTest(row=row):
                _, errors = cs.check_rows(table(row))
                self.assertEqual(len(errors), 1)
                self.assertIn("monotonicity violated", errors[0])

    def test_unparseable_cell_is_an_error(self):
        _, errors = cs.check_rows(table("| Bad | many | 1 | 1 | 1 |"))
        self.assertEqual(len(errors), 1)

    def test_wrong_arity_is_an_error(self):
        _, errors = cs.check_rows(table("| Bad | 1 | 1 | 1 |"))
        self.assertEqual(len(errors), 1)

    def test_non_metric_tables_ignored(self):
        text = ("| Replay path | Closed ranges |\n| --- | ---: |\n"
                "| Straight line | 1,114 |\n\n"
                "| Scope | C units | Functions |\n| --- | ---: | ---: |\n| mm | 58 | 1,680 |\n")
        rows, errors = cs.check_rows(text)
        self.assertEqual((rows, errors), ([], []))

    def test_header_without_separator_is_an_error(self):
        _, errors = cs.check_rows(HEADER + "\n| Row | 1 | 1 | 1 | 1 |\n")
        self.assertTrue(any("separator" in e for e in errors))

    def test_real_scoreboard_has_no_row_errors(self):
        text = (ROOT / "docs" / "whole-kernel-scoreboard.md").read_text(encoding="utf-8")
        rows, errors = cs.check_rows(text)
        self.assertEqual(errors, [])
        self.assertGreaterEqual(len(rows), 26)  # main table plus subsystem tables


class Slug(unittest.TestCase):
    def test_github_slug(self):
        self.assertEqual(cs.github_slug("Write exclusion through direct callees"),
                         "write-exclusion-through-direct-callees")
        self.assertEqual(cs.github_slug("Casts, addresses, allocations and shifts"),
                         "casts-addresses-allocations-and-shifts")
        self.assertEqual(cs.github_slug("x86-64 Ranges!"), "x86-64-ranges")


class CheckLinks(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        (self.root / "other.md").write_text(
            "# Other\n\n## Alpha Section\n\n## Alpha Section\n", encoding="utf-8")

    def write(self, text):
        path = self.root / "scoreboard.md"
        path.write_text(text, encoding="utf-8")
        return path

    def test_valid_local_and_anchor_links(self):
        path = self.write(
            "# Scoreboard\n\n[other](other.md) [anchor](#scoreboard) "
            "[section](other.md#alpha-section) [second](other.md#alpha-section-1) "
            "[external](https://example.invalid/x) [encoded](my%20file.md)\n")
        (self.root / "my file.md").write_text("# Encoded\n", encoding="utf-8")
        links, errors = cs.check_links(path)
        self.assertEqual(errors, [])
        self.assertEqual(links, 5)  # external URL not counted

    def test_missing_file(self):
        _, errors = cs.check_links(self.write("[gone](nope.md)\n"))
        self.assertEqual(len(errors), 1)
        self.assertIn("broken link", errors[0])

    def test_missing_anchor(self):
        _, errors = cs.check_links(self.write("[x](#no-such-heading)\n"))
        self.assertEqual(len(errors), 1)
        self.assertIn("broken anchor", errors[0])
        _, errors = cs.check_links(self.write("[x](other.md#no-such-heading)\n"))
        self.assertEqual(len(errors), 1)

    def test_anchor_in_non_markdown_file_skipped(self):
        (self.root / "data.toml").write_text("x = 1\n", encoding="utf-8")
        _, errors = cs.check_links(self.write("[x](data.toml#anything)\n"))
        self.assertEqual(errors, [])

    def test_links_inside_code_fences_ignored(self):
        _, errors = cs.check_links(self.write("```\n[broken](nope.md)\n```\n"))
        self.assertEqual(errors, [])


class FindShas(unittest.TestCase):
    def test_only_abbreviated_local_ids(self):
        text = ("uses `abc1234` and `deadbeef99`, again `abc1234`;\n"
                "digest `" + "a" * 64 + "`; upstream `" + "b" * 40 + "`; "
                "bare abc1234 and `ABC1234`.\n")
        self.assertEqual(cs.find_shas(text), ["abc1234", "deadbeef99"])


class CheckGit(unittest.TestCase):
    def make_repo(self):
        repo = self.root / "repo"
        repo.mkdir()
        subprocess.run(["git", "init", "-q", str(repo)], check=True)
        (repo / "f.txt").write_text("hi\n", encoding="utf-8")
        subprocess.run(["git", "-C", str(repo), "add", "."], check=True)
        subprocess.run(["git", "-C", str(repo), "-c", "user.name=t",
                        "-c", "user.email=t@example.invalid",
                        "commit", "-qm", "init"], check=True)
        return repo, subprocess.run(["git", "-C", str(repo), "rev-parse", "HEAD"],
                                    check=True, capture_output=True, text=True).stdout.strip()

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)

    def test_existing_and_missing(self):
        repo, head = self.make_repo()
        self.assertEqual(cs.check_git(repo / "docs.md", [head[:8]]), ("ok", []))
        status, errors = cs.check_git(repo / "docs.md", ["0000000"])
        self.assertEqual(status, "failed")
        self.assertEqual(len(errors), 1)

    def test_outside_repo_is_skipped(self):
        self.assertEqual(cs.check_git(self.root / "docs.md", ["abc1234"]),
                         ("skipped", []))

    def test_shallow_clone_is_skipped(self):
        repo, head = self.make_repo()
        shallow = self.root / "shallow"
        # file:// forces a real shallow clone (local clones ignore --depth).
        subprocess.run(["git", "clone", "-q", "--depth", "1",
                        "file://" + str(repo), str(shallow)], check=True)
        self.assertEqual(cs.check_git(shallow / "docs.md", [head[:8]]),
                         ("skipped", []))

    def test_no_shas_is_ok(self):
        self.assertEqual(cs.check_git(self.root / "docs.md", []), ("ok", []))


class FindEdges(unittest.TestCase):
    def test_only_arrow_notation_creates_edges(self):
        text = ("`c6ff1a34` → `d116b91b` and `aaaa111` -> `bbbb222`;\n"
                "building on `c6ff1a34`, superseding `bbbb222`, later fix "
                "`aaaa111`.\n"
                "`aaaa111` → `bbbb222` again.\n")
        self.assertEqual(cs.find_edges(text),
                         [("c6ff1a34", "d116b91b"), ("aaaa111", "bbbb222")])

    def test_edges_inside_fences_ignored(self):
        self.assertEqual(
            cs.find_edges("```\n`aaaa111` → `bbbb222`\n```\n"), [])


class ProvenanceEdges(CheckGit):
    """Explicit `prereq` → `producer` edges must be strict ancestry."""

    def make_two_commits(self):
        repo, first = self.make_repo()
        (repo / "f.txt").write_text("v2\n", encoding="utf-8")
        subprocess.run(["git", "-C", str(repo), "add", "."], check=True)
        subprocess.run(["git", "-C", str(repo), "-c", "user.name=t",
                        "-c", "user.email=t@example.invalid",
                        "commit", "-qm", "second"], check=True)
        second = subprocess.run(
            ["git", "-C", str(repo), "rev-parse", "HEAD"], check=True,
            capture_output=True, text=True).stdout.strip()
        return repo, first, second

    def check(self, repo, first, second, edge):
        path = repo / "scoreboard.md"
        path.write_text("# T\n\n" + edge + "\n", encoding="utf-8")
        return cs.check_scoreboard(
            path, check_git_flag=True, require_git_ok=True)

    def test_prerequisite_ancestor_passes(self):
        repo, first, second = self.make_two_commits()
        report = self.check(repo, first, second,
                            f"`{first[:8]}` → `{second[:8]}`")
        self.assertTrue(report["ok"], report["errors"])
        self.assertEqual(report["git"]["status"], "ok")

    def test_later_fix_as_prerequisite_fails_naming_both(self):
        repo, first, second = self.make_two_commits()
        report = self.check(repo, first, second,
                            f"`{second[:8]}` → `{first[:8]}`")
        self.assertFalse(report["ok"])
        self.assertEqual(report["git"]["status"], "failed")
        self.assertTrue(
            any(f"`{second[:8]}`" in e and f"`{first[:8]}`" in e
                and "strict ancestor" in e for e in report["errors"]),
            report["errors"])

    def test_self_edge_fails(self):
        repo, first, _ = self.make_two_commits()
        report = self.check(repo, first, first,
                            f"`{first[:8]}` → `{first[:8]}`")
        self.assertFalse(report["ok"])
        self.assertTrue(any("strict ancestor" in e for e in report["errors"]),
                        report["errors"])

    def test_prose_building_on_creates_no_edge(self):
        repo, first, second = self.make_two_commits()
        report = self.check(repo, first, second,
                            f"`{second[:8]}` (later fix) building on "
                            f"`{first[:8]}`.")
        self.assertTrue(report["ok"], report["errors"])

    def test_edge_to_missing_commit_fails_on_existence_only(self):
        repo, first, _ = self.make_two_commits()
        report = self.check(repo, first, first,
                            f"`0000000` → `{first[:8]}`")
        self.assertFalse(report["ok"])
        self.assertTrue(any("commit not in git history: 0000000" in e
                            for e in report["errors"]), report["errors"])
        self.assertFalse(any("strict ancestor" in e
                             for e in report["errors"]), report["errors"])


class RequireGitOk(CheckGit):
    """--require-git-ok: a skipped or failed git check must not pass."""

    def test_ok_on_full_history(self):
        repo, head = self.make_repo()
        path = repo / "scoreboard.md"
        path.write_text("# T\n\nCited `" + head[:8] + "`.\n", encoding="utf-8")
        report = cs.check_scoreboard(path, check_git_flag=True, require_git_ok=True)
        self.assertTrue(report["ok"], report["errors"])
        self.assertEqual(report["git"]["status"], "ok")

    def test_missing_id_fails(self):
        repo, _ = self.make_repo()
        path = repo / "scoreboard.md"
        path.write_text("# T\n\nCited `0000000`.\n", encoding="utf-8")
        report = cs.check_scoreboard(path, check_git_flag=True, require_git_ok=True)
        self.assertFalse(report["ok"])
        self.assertTrue(any("git" in e for e in report["errors"]), report["errors"])

    def test_shallow_clone_fails(self):
        repo, head = self.make_repo()
        shallow = self.root / "shallow"
        subprocess.run(["git", "clone", "-q", "--depth", "1",
                        "file://" + str(repo), str(shallow)], check=True)
        path = shallow / "scoreboard.md"
        path.write_text("# T\n\nCited `" + head[:8] + "`.\n", encoding="utf-8")
        report = cs.check_scoreboard(path, check_git_flag=True, require_git_ok=True)
        self.assertFalse(report["ok"])
        self.assertEqual(report["git"]["status"], "skipped")

    def test_outside_repo_fails(self):
        path = self.root / "scoreboard.md"
        path.write_text("# T\n\nCited `abc1234`.\n", encoding="utf-8")
        report = cs.check_scoreboard(path, check_git_flag=True, require_git_ok=True)
        self.assertFalse(report["ok"])

    def test_require_implies_check_git_in_main(self):
        repo, head = self.make_repo()
        inside = repo / "scoreboard.md"
        inside.write_text("# T\n\nCited `" + head[:8] + "`.\n", encoding="utf-8")
        self.assertEqual(cs.main([str(inside), "--require-git-ok"]), 0)
        outside = self.root / "scoreboard.md"
        outside.write_text("# T\n\nCited `abc1234`.\n", encoding="utf-8")
        self.assertEqual(cs.main([str(outside), "--require-git-ok"]), 1)


class RequireLedger(unittest.TestCase):
    """--require-ledger: a canonical ledger needs rows and citations."""

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.path = Path(tmp.name) / "scoreboard.md"

    def write(self, text):
        self.path.write_text(text, encoding="utf-8")
        return self.path

    def test_citation_only_fails_on_rows(self):
        report = cs.check_scoreboard(
            self.write("# T\n\nCited `abc1234`.\n"), require_ledger=True)
        self.assertFalse(report["ok"])
        self.assertTrue(any("no metric rows" in e for e in report["errors"]),
                        report["errors"])
        self.assertFalse(any("no local commit citations" in e
                             for e in report["errors"]), report["errors"])

    def test_table_without_citations_fails_on_citations(self):
        report = cs.check_scoreboard(
            self.write("# T\n\n" + table("| Row | 10 | 5 | 5 | 1 |\n")),
            require_ledger=True)
        self.assertFalse(report["ok"])
        self.assertTrue(any("no local commit citations" in e
                            for e in report["errors"]), report["errors"])
        self.assertFalse(any("no metric rows" in e for e in report["errors"]),
                         report["errors"])

    def test_empty_ledger_fails_on_both(self):
        report = cs.check_scoreboard(self.write("# T\n"), require_ledger=True)
        self.assertFalse(report["ok"])
        self.assertTrue(any("no metric rows" in e for e in report["errors"]),
                        report["errors"])
        self.assertTrue(any("no local commit citations" in e
                            for e in report["errors"]), report["errors"])

    def test_complete_ledger_passes(self):
        report = cs.check_scoreboard(
            self.write("# T\n\n" + table("| Row | 10 | 5 | 5 | 1 |\n")
                       + "\nCited `abc1234`.\n"), require_ledger=True)
        self.assertTrue(report["ok"], report["errors"])

    def test_tracked_scoreboard_is_complete_ledger(self):
        report = cs.check_scoreboard(
            ROOT / "docs" / "whole-kernel-scoreboard.md", require_ledger=True)
        self.assertTrue(report["ok"], report["errors"])

    def test_main_exit_codes(self):
        self.assertEqual(cs.main(
            [str(self.write("# T\n\nCited `abc1234`.\n")), "--require-ledger"]), 1)
        self.assertEqual(cs.main(
            [str(self.write("# T\n\n" + table("| Row | 10 | 5 | 5 | 1 |\n")
                            + "\nCited `abc1234`.\n")), "--require-ledger"]), 0)


class CheckScoreboard(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.path = Path(tmp.name) / "scoreboard.md"

    def test_good_fixture(self):
        self.path.write_text("# T\n\n" + table("| Row | 10 | 5 | 5 | 1 |\n")
                             + "\n[ok](#t)\n", encoding="utf-8")
        report = cs.check_scoreboard(self.path)
        self.assertTrue(report["ok"])
        self.assertEqual((report["rows"], report["links"]), (1, 1))
        self.assertFalse(report["git"]["checked"])

    def test_bad_fixture_reports_every_problem(self):
        self.path.write_text("# T\n\n" + table("| Row | 1 | 2 | 1 | 1 |\n")
                             + "\n[broken](nope.md)\n", encoding="utf-8")
        report = cs.check_scoreboard(self.path)
        self.assertFalse(report["ok"])
        self.assertEqual(len(report["errors"]), 2)

    def test_missing_file(self):
        report = cs.check_scoreboard(self.path.parent / "absent.md")
        self.assertFalse(report["ok"])

    def test_main_json_and_exit_codes(self):
        self.path.write_text("# T\n\n" + table("| Row | 10 | 5 | 5 | 1 |\n"),
                             encoding="utf-8")
        self.assertEqual(cs.main([str(self.path), "--json"]), 0)
        self.path.write_text("# T\n\n" + table("| Row | 1 | 2 | 1 | 1 |\n"),
                             encoding="utf-8")
        self.assertEqual(cs.main([str(self.path), "--json"]), 1)


if __name__ == "__main__":
    unittest.main()
