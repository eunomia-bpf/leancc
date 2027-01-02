#!/usr/bin/env python3
"""Validate `docs/whole-kernel-scoreboard.md` for consistency.

Checks, in one pass:

* every relative markdown link resolves to an existing file, and a
  `#anchor` resolves to a heading in that file (GitHub slug rules);
* every table whose header is
  ``Extracted | LocallyCertified | ConditionallyMachineVerified | ClosedForProperty``
  parses as integers and satisfies
  ``Extracted >= LocallyCertified >= ConditionallyMachineVerified >= ClosedForProperty >= 0``;
* with ``--check-git``, every abbreviated commit id (7-12 lowercase hex
  characters in backticks) exists in the repository's git history, and
  every explicit provenance edge `` `prerequisite` → `producer` `` (the
  only ordering notation the ledger recognizes) names a prerequisite
  that is a strict ancestor of its producer. Ordinary prose such as
  "building on" or "supersedes" creates no edge, and a later fix cited
  after a producer is not required to precede it.

64-hex values are SHA-256 digests and 40-hex values are full upstream
ids; both are provenance metadata only and are never resolved locally.
Without ``--check-git`` git is not consulted at all, so the check is
safe on shallow clones and outside a checkout. ``--require-git-ok``
implies ``--check-git`` and fails whenever the git status is not
``ok`` (for example, skipped on a shallow clone), so CI can require
verifiable history instead of accepting a skipped check.
``--require-ledger`` additionally requires the canonical ledger to
contain at least one parsed metric row and at least one recognized
local commit citation, with a distinct diagnostic for each missing
part, so an empty, citation-only, or table-only file cannot pass.

Usage: python3 scripts/check_scoreboard.py [--json] [--check-git] [--require-git-ok] [--require-ledger] [path]
Exit status is 0 when the scoreboard is consistent, 1 otherwise.
"""
import argparse
import json
import re
import subprocess
import sys
from pathlib import Path
from urllib.parse import unquote

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_PATH = ROOT / "docs" / "whole-kernel-scoreboard.md"
METRICS = ("Extracted", "LocallyCertified",
           "ConditionallyMachineVerified", "ClosedForProperty")

LINK_RE = re.compile(r"\[[^\]]*\]\(([^)\s]+)(?:\s+\"[^\"]*\")?\)")
HEADING_RE = re.compile(r"^(#{1,6})\s+(.*?)\s*#*\s*$")
FENCE_RE = re.compile(r"^\s*```")
# Abbreviated local commit ids only. 64-hex digests and 40-hex upstream
# ids are deliberately excluded (see module docstring).
SHA_RE = re.compile(r"`([0-9a-f]{7,12})`")
# Explicit provenance edges only: `prerequisite` → `producer`. The arrow
# (unicode or ASCII) is the sole ordering notation; prose never creates
# an edge. An edge inside a fenced code block is documentation, not a
# claim, so edge scanning uses prose_lines().
EDGE_RE = re.compile(r"`([0-9a-f]{7,12})`\s*(?:→|->)\s*`([0-9a-f]{7,12})`")
NUMBER_RE = re.compile(r"^\d[\d,]*$")


def prose_lines(text):
    """Yield (lineno, line) outside fenced code blocks."""
    in_fence = False
    for lineno, line in enumerate(text.splitlines(), 1):
        if FENCE_RE.match(line):
            in_fence = not in_fence
            continue
        if not in_fence:
            yield lineno, line


def github_slug(heading):
    """GitHub-style anchor slug for a heading."""
    slug = re.sub(r"[^\w\s-]", "", heading.strip().lower())
    return re.sub(r"\s+", "-", slug)


def heading_slugs(path):
    """Set of anchor slugs for the headings in a markdown file."""
    try:
        text = Path(path).read_text(encoding="utf-8")
    except OSError:
        return set()
    slugs, seen = set(), {}
    for _, line in prose_lines(text):
        m = HEADING_RE.match(line)
        if not m:
            continue
        base = github_slug(m.group(2))
        if base in seen:
            seen[base] += 1
            slugs.add(f"{base}-{seen[base]}")
        else:
            seen[base] = 0
            slugs.add(base)
    return slugs


def parse_number(cell):
    """Parse a metric cell: a plain integer, or `[32 guarded](...)` style."""
    cell = cell.strip()
    link = re.match(r"\[([^\]]*)\]\([^)]*\)", cell)
    if link:
        cell = link.group(1).strip()
    token = cell.split()[0] if cell.split() else ""
    if not NUMBER_RE.match(token):
        raise ValueError(f"not a non-negative integer: {cell!r}")
    return int(token.replace(",", ""))


def _cells(row):
    return [c.strip() for c in row.strip().strip("|").split("|")]


def check_rows(text):
    """Check every four-metric table in the scoreboard text.

    Returns (rows, errors) where rows is a list of dicts with the
    table, line, label and the four parsed counts.
    """
    lines = list(prose_lines(text))
    rows, errors = [], []
    i = 0
    while i < len(lines):
        lineno, line = lines[i]
        if line.startswith("|") and len(_cells(line)) == 5 \
                and [c.strip() for c in _cells(line)[1:]] == list(METRICS):
            # Header found; the next line must be a separator row.
            if i + 1 >= len(lines) or "---" not in lines[i + 1][1]:
                errors.append(f"line {lineno}: metric table header without separator row")
                i += 1
                continue
            j = i + 2
            while j < len(lines) and lines[j][1].startswith("|"):
                rno, rline = lines[j]
                cells = _cells(rline)
                if len(cells) != 5:
                    errors.append(f"line {rno}: expected 5 cells, got {len(cells)}")
                else:
                    try:
                        values = [parse_number(c) for c in cells[1:]]
                    except ValueError as exc:
                        errors.append(f"line {rno}: {exc}")
                    else:
                        if not values[0] >= values[1] >= values[2] >= values[3] >= 0:
                            errors.append(
                                f"line {rno}: monotonicity violated: "
                                + " >= ".join(f"{name}={v}" for name, v in zip(METRICS, values)))
                        rows.append({"line": rno, "label": cells[0],
                                     **dict(zip(METRICS, values))})
                j += 1
            i = j
        else:
            i += 1
    return rows, errors


def check_links(path):
    """Check relative inline links in a markdown file.

    Returns (links, errors); links counts checked relative links.
    External URLs, mailto links and empty targets are ignored.
    """
    path = Path(path)
    text = path.read_text(encoding="utf-8")
    base_dir = path.parent
    slug_cache = {}
    links, errors = 0, []
    for lineno, line in prose_lines(text):
        for m in LINK_RE.finditer(line):
            target = unquote(m.group(1))
            if not target or "://" in target or target.startswith("mailto:"):
                continue
            if target.startswith("#"):
                dest, anchor = path, target[1:]
            else:
                file_part, _, anchor = target.partition("#")
                dest = (base_dir / file_part).resolve() \
                    if file_part else path
            links += 1
            if not dest.is_file():
                errors.append(f"line {lineno}: broken link: {m.group(1)} "
                              f"(no such file: {dest})")
                continue
            if anchor and dest.suffix == ".md":
                if dest not in slug_cache:
                    slug_cache[dest] = heading_slugs(dest)
                if anchor not in slug_cache[dest]:
                    errors.append(f"line {lineno}: broken anchor: {m.group(1)} "
                                  f"(no heading {anchor!r} in {dest.name})")
    return links, errors


def find_shas(text):
    """Abbreviated commit ids cited in backticks, in first-seen order."""
    return list(dict.fromkeys(SHA_RE.findall(text)))


def find_edges(text):
    """Explicit provenance edges ``(prerequisite, producer)`` in the prose.

    Only the `` `prerequisite` → `producer` `` notation declares an edge;
    prose such as "building on" or "supersedes" is deliberately ignored.
    Duplicate edges are reported once, in first-seen order.
    """
    edges = []
    for _lineno, line in prose_lines(text):
        for match in EDGE_RE.finditer(line):
            edge = (match.group(1), match.group(2))
            if edge not in edges:
                edges.append(edge)
    return edges


def check_git(path, shas):
    """Verify abbreviated SHAs against git history.

    Returns (status, errors) with status one of "ok", "skipped" or
    "failed". Skipped (never an error) when git is unavailable, the
    file is not in a repository, or the clone is shallow.
    """
    if not shas:
        return "ok", []
    def run(*args):
        return subprocess.run(["git", "-C", str(path.parent), *args],
                              stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                              text=True)
    try:
        probe = run("rev-parse", "--git-dir")
    except OSError:
        return "skipped", []
    if probe.returncode != 0:
        return "skipped", []
    shallow = run("rev-parse", "--is-shallow-repository")
    if shallow.returncode == 0 and shallow.stdout.strip() == "true":
        return "skipped", []
    missing = []
    for sha in shas:
        if run("cat-file", "-e", f"{sha}^{{commit}}").returncode != 0:
            missing.append(sha)
    if missing:
        return "failed", [f"commit not in git history: {sha}" for sha in missing]
    # Explicit provenance edges: each prerequisite must be a strict
    # ancestor of its producer in full history. Existence alone is not
    # enough -- a later fix cited as a prerequisite would otherwise pass.
    # Unknown endpoints are already reported above; skip them here.
    known = set(shas) - set(missing)
    try:
        text = path.read_text(encoding="utf-8")
    except OSError:
        return "ok", []  # existence-only callers may pass a bare path
    bad = []
    for prerequisite, producer in find_edges(text):
        if prerequisite not in known or producer not in known:
            continue
        if prerequisite == producer:
            bad.append((prerequisite, producer))
            continue
        ancestor = run("merge-base", "--is-ancestor", prerequisite, producer)
        if ancestor.returncode != 0:
            bad.append((prerequisite, producer))
    if bad:
        return "failed", [
            f"provenance edge: `{prereq}` is not a strict ancestor of "
            f"`{producer}` (claimed as a prerequisite)" for prereq, producer in bad]
    return "ok", []


def check_scoreboard(path, check_git_flag=False, require_git_ok=False,
                     require_ledger=False):
    """Run all checks; return a JSON-serialisable report dict.

    With ``require_git_ok``, a git status other than ``ok`` (such as
    ``skipped`` on a shallow clone) is itself an error. With
    ``require_ledger``, at least one parsed metric row and at least
    one recognized local commit citation are required.
    """
    path = Path(path)
    try:
        text = path.read_text(encoding="utf-8")
    except OSError as exc:
        return {"path": str(path), "ok": False, "rows": 0, "links": 0,
                "errors": [f"cannot read {path}: {exc}"], "warnings": [],
                "git": {"checked": False, "status": "skipped", "shas": []}}
    rows, row_errors = check_rows(text)
    links, link_errors = check_links(path)
    errors = row_errors + link_errors
    git = {"checked": check_git_flag, "status": "skipped",
           "shas": find_shas(text)}
    if check_git_flag:
        git["status"], git_errors = check_git(path, git["shas"])
        errors += git_errors
    if require_git_ok and git["status"] != "ok":
        errors.append(f"git check status is {git['status']!r}, expected 'ok' "
                      "(full history required)")
    if require_ledger:
        if not rows:
            errors.append("no metric rows found: canonical ledger requires "
                          "at least one parsed metric table row")
        if not git["shas"]:
            errors.append("no local commit citations found: canonical ledger "
                          "requires at least one abbreviated commit id in backticks")
    return {"path": str(path), "ok": not errors, "rows": len(rows),
            "links": links, "errors": errors, "warnings": [],
            "git": git}


def main(argv=None):
    parser = argparse.ArgumentParser(
        description="Check whole-kernel scoreboard links and coverage monotonicity.")
    parser.add_argument("path", nargs="?", default=str(DEFAULT_PATH),
                        help="scoreboard markdown file (default: %(default)s)")
    parser.add_argument("--json", action="store_true",
                        help="emit the report as JSON only")
    parser.add_argument("--check-git", action="store_true",
                        help="also verify abbreviated commit ids in git history "
                             "(skipped on shallow clones / outside a repo)")
    parser.add_argument("--require-git-ok", action="store_true",
                        help="implies --check-git and fail unless the git "
                             "status is 'ok' (a shallow/offline skip fails)")
    parser.add_argument("--require-ledger", action="store_true",
                        help="require at least one parsed metric row and one "
                             "recognized local commit citation")
    args = parser.parse_args(argv)

    report = check_scoreboard(args.path,
                              check_git_flag=args.check_git or args.require_git_ok,
                              require_git_ok=args.require_git_ok,
                              require_ledger=args.require_ledger)
    if args.json:
        print(json.dumps(report, indent=2))
    else:
        for error in report["errors"]:
            print(f"check_scoreboard: {error}", file=sys.stderr)
        git = report["git"]
        git_note = f", git: {git['status']} ({len(git['shas'])} ids)" \
            if git["checked"] else ""
        verdict = "PASSED" if report["ok"] else "FAILED"
        print(f"check_scoreboard {verdict}: {report['rows']} metric rows, "
              f"{report['links']} relative links checked{git_note} "
              f"({report['path']})")
    return 0 if report["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
