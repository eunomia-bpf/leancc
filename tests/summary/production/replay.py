"""Audit the complete published Lean terms without an IR tree or Linux build."""
from report import HERE, cross_tab, cycles, key, lines, read, table


def replay(source, count):
    cycles.rp.cache.run_lean(source, count, 4096)


def main():
    stats = read(HERE / "summary.json")
    inventory = list(lines(HERE / "cycles.jsonl"))
    assert len(set(map(key, inventory))) == len(inventory) == 5011
    assert table(inventory) == stats["bounds"]
    checked = {key(r): r for r in inventory if r["status"] == "checked"}
    retained = read(HERE / "retained.json")["rows"]
    assert len(set(map(key, retained))) == len(retained) == 262
    for row in retained:
        if row["currentSameInternal"]:
            current = checked[key(row)]
            assert "StepBound" in current["plans"] and current["ssa_sha256"] == row["ssa_sha256"]
        else:
            replay(row["lean"], row["certificates"])
    for row in read(HERE / "heap.json"):
        print(row["unit"], row["name"], flush=True)
        replay(row["lean"], row["theoremCount"])
    pairs = read(HERE / "pairs.json")
    cross = read(HERE / "cross-tab.json")
    assert cross_tab(cross["historicalRows"], pairs) == cross
    assert sum(bool(r["witness"]) for r in pairs) >= 15
    for row in pairs:
        print(row["caller"]["name"], row["targets"][0]["name"], flush=True)
        price = max(t["plan"]["limit"] for t in row["targets"])
        assert row["limit"] == row["callerPlan"]["limit"] * (price + 2)
        replay(row["lean"], row["certificates"])
    for row in read(HERE / "reuse.json"):
        print(row["name"], flush=True)
        assert row["inferences"] == 1 and row["sameProduct"] and row["sameCutMap"]
        expected = {"dispatch.selectors", "ssa.stores", "ssa.steps"}
        assert set(row["consumers"]) == set(row["mutation"]["rejected"]) == expected
        assert all(row["sweep"][k]["tiers"]["ClosedForProperty"] == 1 for k in expected)
        for batch in row["replay"]:
            replay(batch["lean"], batch["certificates"])
        replay(row["mutation"]["lean"], 1)


if __name__ == "__main__":
    main()
