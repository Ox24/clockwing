"""Regenerate the timing grid and check it by direct phase enumeration.

Python 3.10+ and the local Rust project only. Run at the repository root.
"""
import csv
import hashlib
import itertools
import json
import subprocess
from collections import Counter
from functools import lru_cache
from pathlib import Path

OUT = Path("research/results")


def run(name):
    result = subprocess.run(["cargo", "run", "--quiet", "--release", "--locked",
                             "--example", name], check=True, stdout=subprocess.PIPE)
    data = result.stdout.replace(b"\r\n", b"\n")
    (OUT / (name + ".csv")).write_bytes(data)
    return list(csv.DictReader(data.decode().splitlines()))


@lru_cache(maxsize=None)
def clearances(period):
    # Explicit timeline, independent of the compiler's residue computation.
    busy = [150 <= t % 10000 < 208 or 330 <= t % 500 < 384 for t in range(20000)]
    free = [0] * len(busy)
    for t in reversed(range(len(busy)-1)):
        if not busy[t]:
            free[t] = 1 + free[t+1]
    return [min(free[x:10000:period]) for x in range(period)]


def evaluate(row):
    # Independent reference, priced for the fixed 17-instruction diverter.
    # Enumerate every integer phase. Test absolute event order at the
    # adversarial endpoints, without calling the interval checker.
    t, f, j, k, epoch, latest, skew = [row[key] for key in
        ("period", "fresh", "jitter", "step", "epoch", "latest", "skew")]
    work = 20 + k * 17
    local = work + j <= 180
    phases = []
    highest = -1_000_000
    max_count = 0
    best = None
    available = clearances(t)
    lane_phase, lane_max = -1, 0
    for x in range(t):
        # Clock shifts later for the arrival, earlier for overwrite and age.
        read = x
        last_read = x + j
        last_finish = last_read + work
        m = min(read - 100, read - (epoch + latest),
                t + 42 - last_read - 1, epoch + t + 65 - last_read - 1,
                f - last_finish, epoch + f - last_finish)
        if m > highest:
            highest, best = m, x
        if m >= skew:
            phases.append(x)
        if (read >= 100 + skew and read >= epoch + latest + skew and
                last_read < t + 42 - skew and last_read < epoch + t + 65 - skew):
            count = min((180 - j - 20) // k,
                        (f - skew - last_read - 20) // k,
                        (epoch + f - skew - last_read - 20) // k)
            max_count = max(max_count, min(256, count))
            lane_count = min(count, (available[x]-j-20)//k, 256)
            if lane_count >= 17:
                if lane_phase == -1:
                    lane_phase = x
                lane_max = max(lane_count, lane_max)
    if phases:
        assert phases == list(range(row["lower"], row["upper"] + 1))
    else:
        assert row["lower"] > row["upper"]
    expected = dict(work=work, local=int(local), fixed=int(local and 180 in phases),
                    retimed=int(local and bool(phases)), best=best, margin=highest,
                    capacity=max_count,lane_phase=lane_phase,lane_ceiling=lane_max)
    for key, value in expected.items():
        assert value == row[key], (key, value, row)
    assert bool(row["retimed"]) == (max_count >= 17)
    causes = []
    if 180 < max(100, epoch + latest) + skew:
        causes.append("arrival")
    if 180 + j >= min(t + 42, epoch + t + 65) - skew:
        causes.append("overwrite")
    if 180 + j + work > min(f, epoch + f) - skew:
        causes.append("freshness")
    return "+".join(causes) or "fits"


def totals(rows):
    counts = {key: sum(row[key] for row in rows) for key in ("local", "fixed", "retimed")}
    return dict(n=len(rows), **counts, placed=sum(r["lane_phase"] >= 0 for r in rows),
                recovered=counts["retimed"] - counts["fixed"],
                no_phase=counts["local"] - counts["retimed"])


def main():
    OUT.mkdir(exist_ok=True, parents=True)
    records = run("grid")
    rows = [{key: int(value) for key, value in row.items()} for row in records]
    design = list(itertools.product([250, 1000], [240, 360, 420, 1200], [0, 20, 60, 120],
                                    [1, 2, 4, 8], [-160, -80, -40, 0, 40],
                                    [100, 160, 220, 280], [0, 15, 40]))
    assert [tuple(row.values())[:7] for row in rows] == design
    causes = Counter()
    for row in rows:
        result = evaluate(row)
        if row["local"]:
            causes[result] += 1
    line = run("line")
    summary = dict(all=totals(rows), phases_examined=sum(r["period"] for r in rows),
                   fixed_outcomes=causes, simulation=Counter(x["status"] for x in line),
                   grid_sha256=hashlib.sha256((OUT/"grid.csv").read_bytes()).hexdigest())
    for key in ["period", "jitter", "skew", "step", "fresh"]:
        summary[key] = {str(n): totals([r for r in rows if r[key] == n])
                        for n in sorted({r[key] for r in rows})}
    result = json.dumps(summary, indent=2, sort_keys=True) + "\n"
    (OUT/"summary.json").write_bytes(result.encode())
    print(summary["all"], causes)


if __name__ == "__main__":
    main()
