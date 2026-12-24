"""Independent timestamp experiment for the Settle controller.

Exercise all four-offset combinations. Check the CLI's entire visible state,
the standalone Rust runner, and every output byte of each Wasmtime guest.
--kit runs the same CLI and guest checks from an unpacked executable kit.
"""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
from importlib.metadata import version
from itertools import product
import json
import os
from pathlib import Path
import struct
import subprocess
import tempfile

import wasmtime as wasm
from cross_engine import ROOT, test

STATUS = "Ok Invalid Sequence Input Arithmetic Assertion Clock Late Stale Precondition Postcondition".split()
EXE = ".exe" if os.name == "nt" else ""
MAX = 2**32-1
P, J, D, COST = 1000, 10, 2000, 106


def check(ok, message):
    if not ok:
        raise ValueError(message)


class Oracle:
    """Absolute timestamps, an unbounded run of highs and a last decision."""
    def __init__(self):
        self.reset()

    def reset(self):
        self.previous = None
        self.since = None
        self.past = False
        self.highs = 0

    def observe(self, job, received, valid, age, start, elapsed, x):
        fault = 0
        if not valid:
            fault = 1
        elif received != job or (self.previous is not None and job != self.previous + 1):
            fault = 2
        elif start > J:
            fault = 6
        elif x not in (0, 1):
            fault = 3
        elif elapsed < start:
            fault = 6
        elif elapsed+10 > 180 or elapsed+10-start > COST:
            fault = 7
        elif age+elapsed+10-start > 150:
            fault = 8
        if fault:
            self.reset()
            return (fault, 0, 0, 0), (0, 0, 0, 0)
        self.previous = job
        now = P*job+start
        if not x:
            self.since = None
            self.highs = 0
        else:
            if self.since is None:
                self.since = now
            self.highs += 1
        qualified = self.since is not None and now-self.since >= D
        outputs = (0, int(qualified), int(qualified and not self.past), int(self.past and not qualified))
        self.past = qualified
        # The decision above uses only absolute timestamps. Project the
        # oracle's history onto the four exposed state cells for comparison.
        cells = (min(self.highs, 3), (self.since or 0) % P, int(qualified), int(qualified))
        return outputs, cells


def corpus():
    oracle = Oracle()
    inputs, expected = bytearray(), bytearray()
    trace, answers = [], []
    counts, latencies = Counter(), Counter()
    latest, witness = -1, None
    deferred = 0

    def row(job, offset=0, signal=1, valid=1, age=0, finish=None, received=None):
        data = (job, job if received is None else received, valid, age, offset,
                offset+COST-10 if finish is None else finish, signal)
        observed, cells = oracle.observe(*data)
        counts[STATUS[observed[0]]] += 1
        inputs.extend(struct.pack("<6IB127x", *data))
        expected.extend(struct.pack("<4B125x", *observed))
        trace.append(" ".join(map(str, data)))
        answers.append(" ".join(map(str, [job, STATUS[observed[0]], *observed[1:], *cells])))
        return observed

    for offsets in product(range(J+1), repeat=4):
        base = len(trace)
        scans = [row(base+i, u) for i, u in enumerate(offsets)]
        check(all(s[0] == 0 for s in scans), "unexpected fault")
        check(not any(s[1] for s in scans[:2]) and scans[3][1], "onset outside interval")
        first = next(i for i, s in enumerate(scans) if s[1] == 1)
        check(sum(s[2] for s in scans) == 1 and scans[first][2] == 1, "wrong rise count")
        check(row(base+4, signal=0) == (0, 0, 0, 1), "missing falling edge")
        deferred += int(first == 3)
        latency = P*first + offsets[first] + COST - offsets[0]
        latencies[latency] += 1
        if latency > latest:
            latest, witness = latency, offsets
    trials = sum(latencies.values())
    check((trials, deferred, latest) == (14641, 6655, 3115), "timer envelope changed")

    # Faults, competing causes, age and tail boundaries, exhaustion,
    # crossing the signed midpoint and long runs past counter saturation.
    job = len(trace)
    for changes in [dict(age=44), dict(age=45), dict(finish=96), dict(finish=97), dict(finish=140), dict(finish=141),
                    dict(finish=170), dict(finish=171), dict(finish=MAX),
                    dict(offset=1, finish=0), dict(offset=11), dict(offset=MAX, finish=MAX),
                    dict(signal=2), dict(signal=255, offset=11), dict(valid=0),
                    dict(received=42), dict(valid=0, received=42, offset=11)]:
        row(job)
        row(job+1)
        row(job+2, **changes)
        row(job+3)
        row(job+4, signal=0)
        job += 5
    for wrong in [job+4, job+5, job+5, job+6, job+7, 0, 0, 0, 1, 2, 1]:
        row(wrong)
    row(0, valid=0)
    for k in range(2**31-2, 2**31+2):
        row(k)
    row(0, valid=0)
    for k in [MAX-2, MAX-1, MAX, *range(4096)]:
        row(k, k % (J+1))
    row(4096, signal=0)

    report = dict(combinations=trials, qualify_third=trials-deferred, qualify_fourth=deferred,
                  third_scan_early=deferred, peak_handoff_us=latest, witness=list(witness),
                  responses_us={str(k): v for k,v in sorted(latencies.items())},
                  status=dict(counts), rows=len(trace), input_sha256=sha256(inputs).hexdigest(),
                  output_sha256=sha256(expected).hexdigest())
    return bytes(inputs), bytes(expected), trace, answers, report


def replay(cli, trace, answers):
    with tempfile.TemporaryDirectory() as work:
        path = Path(work)/"cases.trace"
        path.write_bytes(("\n".join(trace)+"\n").encode())
        cmd = [cli, "run", "timed/settle.cw", "profiles/local.host", path]
        lines = subprocess.check_output(cmd, cwd=ROOT, timeout=60).decode().splitlines()[1:]
    check(len(lines) == len(answers), "truncated replay")
    for i, (actual, want) in enumerate(zip(lines, answers)):
        check(actual == want, f"CLI row {i} got {actual}, expected {want}")
    # Separate 2 kHz to 1 kHz trace. Odd releases are overwritten. Refuse
    # a missing selected generation, even when a newer frame exists later.
    command = [cli, "route", "timed/warm.route"]
    route = subprocess.check_output(command, cwd=ROOT).decode()
    check("256 / 300 us" in route and "3256 us at job 0" in route, "wrong route bounds")
    result = subprocess.check_output(command+["--replay","timed/warm-source.trace"], cwd=ROOT)
    warm = [s.split(",") for s in result.decode().splitlines() if s.startswith("Warm,")]
    check(len(warm)==11, "missing receiver result")
    for i,out in enumerate([0,0,1,1,0,0,0,0,0,0,1]):
        rec, status, age = ("13","Sequence","-") if i==7 else (str(2*i),"Ok","256")
        check(warm[i][3:5]==[str(2*i),rec] and warm[i][6:10]==[age,age,status,str(out)],
              f"unexpected receiver job {i}")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--kit",action="store_true",help="run from a Linux or Windows kit")
    parser.add_argument("--output",type=Path)
    parser.add_argument("--check",action="store_true")
    args = parser.parse_args()
    base = ROOT/("timed/generated" if args.kit else "dist/timed")/"settle"
    cli = (ROOT if args.kit else ROOT/"target/release")/("clockwing"+EXE)
    inputs, expected, trace, answers, report = corpus()
    replay(cli, trace, answers)
    print("CLI, timer history and selected remote generations agree", flush=True)
    if not args.kit:
        native = subprocess.check_output([base/("runner"+EXE)], input=inputs, timeout=60)
        check(native == expected, "standalone Rust disagrees")
        print("Standalone Rust agrees", flush=True)
    cfg = wasm.Config()
    cfg.consume_fuel = True
    engine = wasm.Engine(cfg)
    # This large buffer and loop are in the test harness only.
    pages = (len(inputs)+len(expected)+65535)//65536
    text = (ROOT/"research/driver.wat").read_text(encoding="utf-8")
    driver = wasm.Module(engine, text.replace("43 43",f"{pages} {pages}").replace("1520000",str(len(inputs))))
    for name in ("direct.wasm", "task.wasm"):
        digest = test(engine, driver, (base/name).read_bytes(), inputs, expected)
        if name == "direct.wasm":
            report["direct_sha256"] = digest
        print(name, report["rows"], "status and all output bytes agree", flush=True)
    report["wasmtime"] = version("wasmtime")
    encoded = (json.dumps(report,indent=2,sort_keys=True)+"\n").encode()
    if args.check:
        check(encoded == (ROOT/"research/results/timers.json").read_bytes(), "changed results")
    if args.output:
        args.output.write_bytes(encoded)
    print(report["qualify_third"],"third,",report["qualify_fourth"],"fourth,",
          report["peak_handoff_us"],"us peak",report["witness"])


if __name__ == "__main__":
    main()
