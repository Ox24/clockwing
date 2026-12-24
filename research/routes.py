"""Independent event calendars for the three-node Cooling experiment.

The oracle creates literal lists of early and late deliveries. It consumes
those lists with binary search. There is no call to the Rust selector.
"""
from argparse import ArgumentParser
from bisect import bisect_right
from collections import Counter
import csv
from hashlib import sha256
import json
import re
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "research/results"
CLI = ROOT / "target/release" / ("clockwing.exe" if sys.platform == "win32" else "clockwing")
ROUTE = "networks/cooling.route"
STEPS = range(-6, 12)


def check(test, why):
    if not test:
        raise ValueError(why)


class Mailbox:
    """The earliest and latest possible arrivals for consecutive jobs."""
    def __init__(self, period, offset, response):
        self.nominal = [offset + period*k for k in STEPS]
        self.first = [x-3+20 for x in self.nominal]
        self.last = [x+3+response+80 for x in self.nominal]

    def read(self, nominal):
        # Earliest read in a late network, latest read in an early network.
        a = bisect_right(self.last, nominal-3)-1
        b = bisect_right(self.first, nominal+3+10)-1
        check(0 <= a <= b < len(STEPS)-1, "calendar too short")
        return a if a == b else None


def rust_runs(artifact):
    rows = list(csv.DictReader(artifact.decode().splitlines()))
    check(rows and rows[0]["middle_us"] == "0", "empty or partial map")
    at, column = 0, 0
    lookup = [[] for _ in range(750)]
    for row in rows:
        a, b, stop = [int(row[k]) for k in ("middle_us", "last_start_us", "last_end_exclusive_us")]
        check(a == at and b == column and b < stop <= 1000, "overlap, gap or invalid phase")
        lookup[at].extend([row["outcome"]]*(stop-b))
        column = stop
        if column == 1000:
            at += 1
            column = 0
    check((at, column) == (750, 0), "map ended prematurely")
    return lookup


def reproduce(artifact, tight):
    rust = rust_runs(artifact)
    strict = rust_runs(tight)
    ages = Counter()
    strict_pass = 0
    sensor = Mailbox(500, 40, 38)
    histogram = Counter()
    age_counts = Counter()
    saved = 0
    best, worst = None, None
    for middle in range(750):
        # Two releases cover a full repetition of the first edge.
        filter_box = Mailbox(750, middle, 48)
        pairs = [(m, sensor.read(m)) for m in (middle, middle+750)]
        if any(s is None for m, s in pairs):
            reason = "middle_ambiguous"
        else:
            first_delta = max(m-sensor.nominal[s] for m, s in pairs)
            reason = "middle_stale" if first_delta+3+3+48 > 500 else None
        if reason:
            check(rust[middle] == strict[middle] == [reason]*1000, f"upstream mismatch at {middle}")
            histogram[reason] += 1000
            continue

        # Include previous generations for first-cycle reads. The lookup
        # covers every middle job reachable in this three-job sink window.
        origins = {}
        for j in range(STEPS.index(-3), STEPS.index(4)+1):
            t = filter_box.nominal[j]
            i = sensor.read(t)
            check(i is not None, "unstable middle generation")
            origins[j] = sensor.nominal[i]
        for last in range(1000):
            age, second_delta, history = 0, 0, 0
            result = "admitted"
            for t in (last, last+1000, last+2000):
                j = filter_box.read(t)
                if j is None:
                    result = "last_ambiguous"
                    break
                second_delta = max(second_delta, t-filter_box.nominal[j])
                age = max(age, (t+3+46) - (origins[j]-3))
                history = max(history, (t+3+46) - (origins[j-1]-3))
            if result == "admitted" and age > 940:
                result = "last_stale"
            check(result == rust[middle][last], f"phase mismatch at {middle}, {last}")
            expected = "last_history" if result == "admitted" and history > 1850 else result
            check(expected == strict[middle][last], f"history mismatch at {middle}, {last}")
            strict_pass += expected == "admitted"
            histogram[result] += 1
            if result == "admitted":
                check(history <= 1940, "age of earlier sample exceeds route limit")
                ages[history] += 1
                age_counts[age] += 1
                if best is None or age < best[0]:
                    best = (age, middle, last)
                if worst is None or age > worst[0]:
                    worst = (age, middle, last)
                if first_delta + second_delta + 3 + 3 + 46 > 940:
                    saved += 1
    check(sum(histogram.values()) == 750_000, "incomplete sweep")
    return dict(pairs=750_000, outcome=dict(histogram),
                admitted_but_rejected_by_separate_maxima=saved,
                earliest_minimum=dict(age_us=best[0], filter_us=best[1], fan_us=best[2]),
                earliest_maximum=dict(age_us=worst[0], filter_us=worst[1], fan_us=worst[2]),
                admitted_age_counts=dict(age_counts), history_counts=dict(ages),
                admitted_at_1850=strict_pass, strict_sweep_sha256=sha256(tight).hexdigest(),
                sweep_sha256=sha256(artifact).hexdigest())


def command(*args, expected=0, input_bytes=None):
    call = subprocess.run(args, cwd=ROOT, input=input_bytes, capture_output=True)
    check(call.returncode == expected, str(args) + "\n" + (call.stdout+call.stderr).decode()[:2000])
    return call.stdout if not expected else call.stdout + call.stderr


def verify():
    progress = command(CLI, "route", ROUTE, "--verify")
    check(b"Oldest new sample 922 / 940" in progress and b"separate maxima 1172" in progress,
          "unexpected cooling result")
    rejected = command(CLI, "route", "networks/ambiguous.route", expected=1)
    check(b"AMBIGUOUS" in rejected, "expected unstable generation")
    history = command(CLI, "route", "networks/tight.route", expected=1)
    check(b"HISTORY" in history and b"1922 us exceeds 1850" in history, "history limit missed")
    lean = command(CLI, "route", ROUTE, "--lean")
    for i, stage in enumerate(("sensor", "filter", "fan")):
        timing = (ROOT / "dist/networks"/stage/"Timing.lean").read_bytes()
        reference = re.findall(rb"def objectWords : List Nat := (\[[0-9, ]+\])", timing)
        check(len(reference) == 1 and (f"def words{i} : List Nat := ".encode()+reference[0]) in lean,
              "history graph has different words from the checked task")
    for before, after in [(b"def depth1 : Nat := 1", b"def depth1 : Nat := 0"),
                          (b"1922", b"1921")]:
        check(before in lean, "missing mutation point")
        command("lean", "--stdin", input_bytes=lean.replace(before, after), expected=1)
    # Keep syntax, proof and input sizes intact, lower the computed maximum.
    bad = lean.replace(b" 922", b" 921")
    check(lean != bad, "missing maximum")
    report = command("lean", "--stdin", input_bytes=bad, expected=1)
    check(b"error:" in report, "altered age certificate unexpectedly accepted")
    replay = command(CLI, "route", ROUTE, "--replay", "networks/temperatures.trace")
    rows = list(csv.DictReader(replay.decode().splitlines()))
    check(len(rows) == 65, "incomplete controller replay")
    errors = [(r["node"], r["job"], r["status"], r["output"]) for r in rows if r["status"] != "Ok"]
    check(errors == [("Filter", "8", "Sequence", "0"), ("Fan", "6", "Invalid", "1")],
          "fault propagation changed")
    for name, peak in [("Probe", 28), ("Filter", 464), ("Fan", 922)]:
        selected = [r for r in rows if r["node"] == name and r["status"] == "Ok"]
        check(max(int(r["actual_age_us"]) for r in selected) == peak, "age witness changed")
    return replay


def main():
    parser = ArgumentParser()
    parser.add_argument("--check", action="store_true", help="compare with the archive without writing")
    args = parser.parse_args()
    replay = verify()
    artifact = command(CLI, "route", ROUTE, "--sweep")
    tight = command(CLI, "route", "networks/tight.route", "--sweep")
    summary = reproduce(artifact, tight)
    summary["replay_sha256"] = sha256(replay).hexdigest()
    outputs = {"route-sweep.csv": artifact, "route-replay.csv": replay,
               "route.json": (json.dumps(summary, indent=2, sort_keys=True)+"\n").encode()}
    for name, content in outputs.items():
        path = OUT/name
        if args.check:
            check(content == path.read_bytes(), name+" changed")
        else:
            path.write_bytes(content)
    print("All 750,000 phase pairs match the event calendars")
    print(summary["outcome"], "recovered", summary["admitted_but_rejected_by_separate_maxima"])
    print("Best age", summary["earliest_minimum"], "admitted at 1850", summary["admitted_at_1850"])


if __name__ == "__main__":
    main()
