"""Check the published numbers from the release data, without rerunning the probe."""
from collections import Counter
import csv
from hashlib import sha256
import json
from pathlib import Path
from probe import report, summarize

DATA = Path(__file__).resolve().parent / "results"


def read_csv(name):
    with (DATA / name).open(encoding="utf-8", newline="") as stream:
        return list(csv.DictReader(stream))


def require(test, label):
    if not test:
        raise ValueError(f"release evidence mismatch in {label}")


def main():
    summary = json.loads((DATA / "summary.json").read_bytes())
    require(sha256((DATA / "grid.csv").read_bytes()).hexdigest() == summary["grid_sha256"], "grid")
    rows = [{key: int(field) for key, field in row.items()} for row in read_csv("grid.csv")]
    require(sum(row["period"] for row in rows) == summary["phases_examined"] == 4800000,
            "phase count")
    require(all(row["fixed"] <= row["retimed"] <= row["local"] for row in rows), "nesting")
    require(all(row["lane_phase"] < 0 or row["retimed"] for row in rows), "lane feasibility")
    counts = dict(n=len(rows), local=sum(r["local"] for r in rows),
                  fixed=sum(r["fixed"] for r in rows), retimed=sum(r["retimed"] for r in rows),
                  recovered=sum(r["retimed"] and not r["fixed"] for r in rows),
                  placed=sum(r["lane_phase"] >= 0 for r in rows),
                  no_phase=sum(r["local"] and not r["retimed"] for r in rows))
    require(counts == summary["all"] == dict(n=7680, local=6240, fixed=1561, retimed=2962,
                                             recovered=1401, placed=1809, no_phase=3278), "counts")
    require(Counter(row["status"] for row in read_csv("line.csv")) == summary["simulation"],
            "process-image simulation")
    trials = json.loads((DATA / "differential.json").read_bytes())
    expected = {"diverter", "envelope", "level", "limit", "thermal", "rank"}
    require(set(trials["counts"]) == expected, "complete differential suite")
    require(all(sum(v.values()) == trials["rows_per_task"] == 10000
                for v in trials["counts"].values()), "scan counts")
    modules = json.loads((DATA / "wasm.json").read_bytes())
    require(set(modules) == set(trials["counts"]), "direct module set")
    for task, result in modules.items():
        f = result["functions"]
        scan = f["begin"]["path_bound"] + f["finish"]["path_bound"]
        total = scan + 128 * (f["put"]["path_bound"] + f["get"]["path_bound"])
        require(result["pages"] == 1 and scan == result["scan_path_bound"] and
                total == result["full_transfer_path_bound"], task)
    sample = modules["diverter"]
    require((sample["bytes"], sample["scan_path_bound"], sample["full_transfer_path_bound"])
            == (1519, 174, 2478), "diverter direct Wasm results")

    desktop = DATA / "desktop"
    stored = json.loads((desktop / "observations.json").read_bytes())
    archive = []
    for i in range(1, 4):
        rows, measurements = summarize(desktop / f"run{i}.csv")
        require(stored["runs"][i-1] == measurements and len(rows) == 5000, f"desktop run {i}")
        archive.extend(rows)
    pooled = report(archive)
    require(pooled == stored["pooled"], "pooled measurements")
    expected = dict(cycles=15000, beyond_jitter=14934, late=9373, beyond_deadline=8759,
                    above_tail=1, accepted_beyond_deadline=0)
    require(all(pooled[key] == n for key, n in expected.items()), "desktop events")
    require(sum(r["prepare_ns"] > 44000 for r in archive) == 5, "preparation exceptions")
    require([r["wake_ns"] + r["prepare_ns"] for r in archive if r["finish_ns"] > 10000]
            == [47900], "tail exception")
    print("Release counts, schedule results and archived desktop statistics agree.")


if __name__ == "__main__":
    main()
