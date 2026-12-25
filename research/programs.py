"""Cross-target experiments for the function language. Run from the repository root.

The expected results below use direct mathematical formulas and simple Python
state, independent of the compiler, its register machine and its emitted modules.
The driver owns its batching memory. A guest receives one invocation at a time.
"""
import argparse
from collections import Counter
import hashlib
from itertools import combinations
import json
import re
from pathlib import Path
import struct
import subprocess
import sys
import tempfile
import wasmtime as wasm

from cross_engine import test
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
import programs as builds

ROWS = 10_000
# Values are packed without ABI padding. Only bool occupies one byte.
# name → (arguments, results, deadline, fallback, malformed first component).
SPEC = {
    "transpose": ("16i", "16i", 158, (0,)*16, 128),
    "edit": ("6i", "i", 250, (3,), 256),
    "credit": ("3i", "3i", 500, (3,0,1), 3),
    "segments": ("6i", "B2i", 300, (0,0,0), 256),
    "center": ("4i", "4i", 200, (0,0,0,0), 32768),
    "maximum": ("4i", "i", 120, (0,), 32768),
    "search": ("5i", "Bi", 250, (0,0), 8),
    "prefix": ("5i", "4i", 200, (0,0,0,0), 32768),
    "batch": ("4i", "i", 400, (0,), 256),
    "motion": ("2i", "2i", 150, (0, 0), 32768),
    "frames": ("4i", "3i", 200, (0, 0, 0), -4096),
    "filter": ("i", "i", 125, (0,), 2048),
    "packets": ("iiB4i", "iB", 160, (0, 0), 4),
    "dispatch": ("Bi" * 4, "i", 250, (4,), 2),
    "blend": ("9i", "4i", 300, (0, 0, 0, 0), 256),
    "stream": ("ii", "i", 210, (2,), 3),
    "varint": ("i", "4i", 300, (0,0,0,1), 65536),
    "slots": ("3i", "Bi", 500, (0,0), 3),
    "channel": ("6i", "Bi", 300, (0,0), 32768),
}


# Each column pairs one position from each side, or contains a gap.
# Choose two equally sized subsets in increasing order for the paired
# columns. The cost of the remaining gaps is independent of their order.
PAIRS = [(a, b) for k in range(4) for a in combinations(range(3), k)
         for b in combinations(range(3), k)]


def alignment_cost(word, other):
    assert len(PAIRS) == 20
    return min(6 - 2*len(a) + sum(word[i] != other[j] for i, j in zip(a, b, strict=True))
               for a, b in PAIRS)


def partitions(prefix=()):
    """One representative for each possible equality pattern on six bytes."""
    if len(prefix) == 6:
        yield prefix
        return
    for value in range(max(prefix, default=-1)+2):
        yield from partitions((*prefix, value))


EQUALITY = list(partitions())
assert len(EQUALITY) == len(set(EQUALITY)) == 203


def signed_divide(v, n):
    return v // n if v >= 0 else -((-v) // n)


def stimulus(name, index, state, draw):
    pos = index % 16
    if name == "transpose":
        if index < 32:
            return [(-128 if index < 16 else 127) if i == pos else 0 for i in range(16)]
        return [draw(256)-128 for _ in range(16)]
    if name == "edit":
        if index < len(EQUALITY):
            return list(EQUALITY[index])
        alphabet = (2, 3, 5, 256)[index % 4]
        return [draw(alphabet) for _ in range(6)]
    if name == "credit":
        # Deliberately vary both the selected quantity and the ignored one.
        if index < 27:
            return [index // 9, 1 + index // 3 % 3, 1 + index % 3]
        return [draw(3), 1 + draw(3), 1 + draw(3)]
    if name == "slots":
        if index < 8:
            return [(0,0,1,1,2,1,1,2)[index], index%2, (0,255,255,0,1,255,0,42)[index]]
        op,slot = draw(3),draw(2)
        old = state[slot]
        return [op,slot,old if old is not None and draw(2) else draw(256)]
    if name == "search":
        xs = [draw(8) for _ in range(4)]
        key = draw(8)
        if pos < 4:
            xs[pos] = key
            xs[3] = key
        return [*xs, key]
    if name == "prefix":
        if index < 80:
            xs = [32767 if index & (1<<i) else -32768 for i in range(4)]
            return [*xs, index//16]
        return [*(draw(65536)-32768 for _ in range(4)), draw(5)]
    if name == "batch":
        values = [0,1,254,255]
        if index < 256:
            return [values[index >> (2*i) & 3] for i in range(4)]
        return [[0,255,draw(256),draw(256)][draw(4)] for _ in range(4)]
    if name == "motion":
        if index < 4:
            return [-32768, 32767] if index%2==0 else [32767, -32768]
        return [draw(65536)-32768,draw(65536)-32768]
    if name == "segments":
        xs = [255 if index & (1<<i) else 0 for i in range(4)] if index < 16 else [draw(256) for _ in range(4)]
        total = sum(xs)
        size = (total,max(0,total-1),min(1020,total+1),draw(1021))[pos%4]
        return [*xs,(index//4)%4,size]
    if name in ("maximum","center"):
        if index < 16:
            return [32767 if index & (1<<i) else -32768 for i in range(4)]
        return [draw(65536)-32768 for _ in range(4)]
    if name == "frames":
        endpoints = [-4095, 4095]
        if index < 16:
            return [endpoints[index >> i & 1] for i in range(4)]
        return [draw(8191) - 4095 for _ in range(4)]
    if name == "channel":
        edges = [-2147483648,-2147483647,-2,-1,0,1,2,2147483647]
        vals = [draw(1<<32)-(1<<31) for _ in range(4)]
        k = index%4
        if index < 64 or pos < 8:
            vals[k] = edges[index%8]
            return [k,*vals,edges[index//8%8]]
        return [[-32768,32767,4,-1,k,k,k,k][pos-8], *vals, draw(1<<32)-(1<<31)]
    if name == "varint":
        edges = [0,1,126,127,128,129,16382,16383,16384,16385,65534,65535]
        return [edges[index] if index < len(edges) else draw(65536)]
    if name == "filter":
        return [[-2047, 0, 2047, 0][pos] if pos < 4 else draw(4095)-2047]
    if name == "packets":
        key = index % 4
        size = 1 + draw(65534)
        slots = [draw(65536) for _ in range(4)]
        slots[key] = size + (index // 4 % 3 - 1)
        return [key, size, index // 12 % 2, *slots]
    if name == "dispatch":
        result = []
        for i in range(4):
            due = 65535 if index < 16 else 0 if index < 32 else draw(65536)
            result += [index >> i & 1, due]
        return result
    if name == "blend":
        return [*[draw(256) for _ in range(8)], index % 256]
    if name == "stream":
        if pos in (0, 10):
            return [1, 254 if not pos else draw(256)]
        if pos == 14:
            return [2, 0]
        if pos == 7:
            return [0, ((state[0] or 0)+1) % 256]
        return [0, state[0] if state[0] is not None else draw(256)]
    raise ValueError(name)


def oracle(name, xs, state):
    if name == "transpose":
        rows = [xs[i:i+4] for i in range(0, 16, 4)]
        return [value for column in zip(*rows, strict=True) for value in column]
    if name == "edit":
        return [alignment_cost(xs[:3], xs[3:])]
    if name == "credit":
        op,take,give = xs
        target = state[0] + (-take,give,0)[op]
        if target < 0:
            return [1,0,-target]
        if target > 3:
            return [2,0,1]
        state[0] = target
        return [0,target,1]
    if name == "slots":
        op,slot,user = xs
        if op == 0 and state[slot] is None:
            state[slot] = user
        if op == 1 and state[slot] == user:
            state[slot] = None
        return [0,0] if state[slot] is None else [1,state[slot]]
    if name == "search":
        data, key = xs[:-1], xs[-1]
        return [1, data.index(key)] if key in data else [0, 0]
    if name == "prefix":
        return [sum(xs[:i+1]) if i < xs[4] else 0 for i in range(4)]
    if name == "batch":
        prefix = xs[:xs.index(0)] if 0 in xs else xs
        return [sum(x for x in prefix if x != 255)]
    if name == "motion":
        previous = state[:2]
        state[:2] = xs
        return [a-b for a,b in zip(xs,previous,strict=True)]
    if name == "segments":
        index,available = xs[-2:]
        items = xs[:4]
        if sum(items) > available:
            return [0,0,0]
        return [1,sum(items[:index]),sum(items[:index+1])]
    if name == "center":
        bias = signed_divide(sum(xs), len(xs))
        return [x-bias for x in xs]
    if name == "maximum":
        return [max(xs)]
    if name == "frames":
        return [min(xs), max(xs), signed_divide(sum(xs), 4)]
    if name == "channel":
        i,*values,d = xs
        if not 0 <= i < len(values) or d == 0 or (values[i],d)==(-2147483648,-1):
            return [0,0]
        return [1,signed_divide(values[i], d) if d > 0 else -signed_divide(values[i],-d)]
    if name == "varint":
        x = xs[0]
        used = max(1,(x.bit_length()+6)//7)
        data = [((x>>(7*k))&127) | (128 if k+1<used else 0) for k in range(3)]
        return [*data,used]
    if name == "filter":
        state.insert(0, xs[0])
        del state[4:]
        return [signed_divide(state[0] + 3*state[1] + 3*state[2] + state[3], 8)]
    if name == "packets":
        tag, size, urgent, *free = xs
        ok = free[tag] >= size
        return [int(ok)*(1 if urgent else 2+tag), int(ok)]
    if name == "dispatch":
        ready = [(xs[2*i+1], i) for i in range(4) if xs[2*i]]
        return [min(ready)[1] if ready else 4]
    if name == "blend":
        # Algebraically rearranged to avoid using the program's two products.
        return [b + ((a-b)*xs[-1]+127)//255 for a, b in zip(xs[:4], xs[4:8])]
    if name == "stream":
        event, seq = xs
        accept = event == 1 or (not event and seq == state[0])
        state[0] = (seq+1) % 256 if accept else None
        return [2 if event == 2 else 0 if accept else 1]
    raise ValueError(name)


def vectors(name):
    infmt, outfmt, deadline, fallback, invalid = SPEC[name]
    rows = bytearray()
    outputs = bytearray()
    statuses = Counter()
    initial = {"credit": [1], "stream": [None], "slots": [None, None]}.get(name, [0]*4)
    state = initial.copy()
    seed = 12032026

    def draw(n):
        nonlocal seed
        seed = (1664525*seed + 1013904223) % (1 << 32)
        return seed*n >> 32

    for j in range(ROWS):
        values = stimulus(name, j, state, draw)
        # Run every equality pattern and the other deterministic prefixes without faults.
        prefix = len(EQUALITY) if name == "edit" else 97
        mode = j % 97 if j >= prefix else 90
        valid, seq, age, start, end = 1, j, 0, j % 11, 40
        status = 0
        if mode == 0:
            valid, status = 0, 1
        elif mode == 1:
            seq, status = j-1, 2
        elif mode == 2:
            values[0], status = invalid, 3
        elif mode == 3:
            start, end, status = 10, 9, 6
        elif mode == 4:
            end, status = deadline-9, 7
        elif mode == 5:
            age, status = deadline+start-49, 8
        elif mode == 6:
            age, status = 0xffffffff, 8
        elif mode == 7:
            end = deadline-10
        elif mode == 8:
            age = deadline+start-50
        elif mode == 9 and name == "packets":
            values[1], status = 0, 9
        if status:
            answer = fallback
            state = initial.copy()
        else:
            answer = oracle(name, values, state)
        statuses[str(status)] += 1
        rows.extend(struct.pack("<6I", j, seq, valid, age, start, end))
        rows.extend(struct.pack("<"+infmt, *values).ljust(128, b"\0"))
        outputs.append(status)
        outputs.extend(struct.pack("<"+outfmt, *answer).ljust(128, b"\0"))
    assert len(rows) == ROWS*152 and len(outputs) == ROWS*129
    return bytes(rows), bytes(outputs), dict(statuses)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def experiment(name, engine, driver, folder, kit):
    rows, expected, stats = vectors(name)
    with tempfile.TemporaryDirectory() as work:
        runner = (builds.native(folder, Path(work), portable=False) if kit
                  else folder / ("runner"+builds.EXE))
        got = subprocess.run([runner], input=rows, capture_output=True, check=True, timeout=90).stdout
        if got != expected:
            assert len(got) == len(expected), (name, len(got))
            offset = next(i for i, b in enumerate(got) if b != expected[i])
            raise ValueError(f"{name} native row {offset//129} byte {offset%129} differs")
        for file in ("portable.wasm", "direct.wasm"):
            test(engine, driver, (folder/file).read_bytes(), rows, expected)
        # Check both modules in an engine with a separate implementation.
        (Path(work) / "rows").write_bytes(rows)
        (Path(work) / "expected").write_bytes(expected)
        subprocess.run(["node", "research/programs.mjs", folder, work, name,
                        "kit" if kit else "source"], check=True, timeout=120)
    source = Path("programs") / f"{name}.cw"
    listing = (folder/"listing.txt").read_text(encoding="utf-8")
    fields = re.search(r"Reused literal loads · (\d+)\nfn (\w+(?:\[\d+\])?)  line \d+  slots 0\.\.(\d+) ",listing)
    assert fields, (name, listing.splitlines()[:3])
    reused, entry, cost = fields.groups()
    reused, cost = int(reused), int(cost)
    report = (folder/"report.txt").read_text(encoding="utf-8")
    response, deadline = map(int, re.search(r"jitter = (\d+) us / (\d+) us deadline", report).groups())
    assert response == 30 + 2*cost and response <= deadline == SPEC[name][2]
    return dict(entry=entry, rows=ROWS, status=stats, slots=cost, reused=reused, response_us=response,
                deadline_us=deadline, guest_bytes=(folder/"direct.wasm").stat().st_size,
                input_sha256=digest(rows), output_sha256=digest(expected),
                source_sha256=digest(source.read_bytes()), direct_sha256=digest((folder/"direct.wasm").read_bytes()))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kit", action="store_true")
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--output", type=Path, default=Path("research/results/programs.json"))
    args = parser.parse_args()
    base = Path("programs/generated" if args.kit else "dist/programs")
    cfg = wasm.Config()
    cfg.consume_fuel = True
    engine = wasm.Engine(cfg)
    driver = wasm.Module(engine, Path("research/driver.wat").read_text(encoding="utf-8"))
    results = {}
    assert set(SPEC) == {k for k, item in builds.cases().items() if not item.get("library")}
    for name in sorted(SPEC):
        results[name] = experiment(name, engine, driver, base/name, args.kit)
        print(name, ROWS, "calls match the reference on five execution paths", flush=True)
    total = sum(v["rows"] for v in results.values())
    report = {"programs": results, "rows": total, "executions": 5*total,
              "paths": ["native", "V8 direct", "V8 portable", "Wasmtime direct", "Wasmtime portable"]}
    if args.check:
        assert json.loads(args.output.read_bytes()) == report, "experiment disagrees with saved record"
    else:
        args.output.write_bytes((json.dumps(report, indent=2, sort_keys=True)+"\n").encode())
    print(total, "rows,", total*5, "executions. Fault and all 128 output bytes compared.")


if __name__ == "__main__":
    main()
