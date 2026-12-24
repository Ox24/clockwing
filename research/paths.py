"""Check the cost claims against the actual code and two engines.

The symbolic query uses only decoded instructions and the cost claims,
never the Lean computation of a path. Concrete runs use both a stock
module and an instrumented copy. Rebuild before running this experiment.
"""
from argparse import ArgumentParser
from hashlib import sha256
from importlib.metadata import version
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

import wasmtime
import z3 as z

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "validation"))
from check import query, symbolic
from reference import bytes_of, Program, read
from wasm import bv, Execution, Module, require

RESULT = ROOT / "research/results/paths.json"
EXPECTED = {"pass": 0, "stale": 8, "invalid": 1, "sequence": 2, "late": 7, "clock": 6}


def thresholds(proof):
    def numbers(pattern):
        found = re.findall(pattern, proof)
        require(len(found) == 1, "missing or ambiguous cost claim")
        return tuple(map(int, found[0]))
    first, second = numbers(r"first plan = (\d+) ∧ second plan = (\d+)")
    head, tail = numbers(r"Transfer.Simultaneous published (\d+) (\d+)")
    paired = int(re.search(r"joint plan = (\d+) := by decide", proof)[1])
    require(head + tail == paired, "no common maximum witness")
    return dict(structural=[first, second], begin=head, finish=tail, paired=paired)


def exceeds(steps, limit):
    # Every occurrence contributes one, even for equal predicates.
    groups = {}
    for step in steps:
        groups[step] = groups.get(step, 0) + 1
    return z.PbGe(list(groups.items()), limit + 1)


def symbolic_limits(file, reference, limits):
    code = Module.parse(file, reference.n)
    require(code.initial == reference.expected_data(), "data segment disagrees with the listing")
    before = symbolic("prior", 528)
    before[512:516] = bytes_of(bv(0), 4)
    head, tail = [], []
    args = z.BitVecs("expected received valid age start", 32)
    begin = Execution(code, "begin", args, before.copy(), head)
    pending = begin.memory.copy()
    pending[:128] = symbolic("replacement", 128)
    finish = Execution(code, "finish", [z.BitVec("elapsed", 32)], pending, tail)
    # Allow every scratch byte, input and old output. Start with no
    # assumption at all on old state, including the clock continuity cells.
    tests = {
        "trap_or_protocol": z.Or(*begin.traps, *finish.traps, begin.result != 0,
                                  read(pending, 512) != 0, finish.result == -1),
        "pair": exceeds(head + tail, limits["paired"]),
        "finish": exceeds(tail, limits["finish"]),
    }
    for key, formula in tests.items():
        require(query([formula], key) is None, "counterexample to " + key)
    states = []
    for at, (_, low, high, _) in reference.states.items():
        if reference.clock is not None and at >= 56:
            continue
        value = read(before, 384 + at)
        states.extend((value >= low, value <= high))
    too_long = exceeds(head, limits["begin"])
    require(query([*states, too_long], "invariant") is None, "head bound exceeded in range")
    if query([too_long], "arbitrary old state") is None:
        return None
    # Reproducible, deliberately invalid initial condition. A fixed
    # witness avoids recording an arbitrary model chosen by a solver.
    fixed = [a == v for a, v in zip(args, [0, 0, 1, 0, 0])]
    fixed += [v == 0 for v in before[:128]]
    fixed += [read(before, 384) == 2000, read(begin.memory, 516) == 10]
    fixed += [exceeds(head, limits["structural"][0]-1)]
    require(query([too_long, *fixed], "corrupted state") is not None, "missing fixed negative control")
    return dict(cell=0, value=2000, inputs="zero", fault="Postcondition", begin=limits["structural"][0])


def concrete(file, limits):
    with tempfile.TemporaryDirectory() as work:
        records = json.loads(subprocess.check_output(
            ["node", ROOT / "research/counts.cjs", file, work], timeout=30))
        instrumented = (Path(work) / "instrumented.wasm").read_bytes()
    require(set(records) == set(EXPECTED), "experiment cases changed")
    engine = wasmtime.Engine()
    for raw, measure in ((file.read_bytes(), False), (instrumented, True)):
        module = wasmtime.Module(engine, raw)
        require(not module.imports, "unexpected import")
        for key, visits in records.items():
            store = wasmtime.Store(engine)
            guest = wasmtime.Instance(store, module, []).exports(store)
            require(len(visits) == 2, "expected two scans")
            def ticks():
                return guest["ticks"].value(store) if measure else 0
            for index, row in enumerate(visits):
                start = ticks()
                for k in range(128):
                    require(guest["put"](store, k, 0) == 0, "input write failed")
                before = ticks()
                if measure:
                    require(before - start == row["writes"] == 12*128, "write cost mismatch")
                require(guest["begin"](store, *row["args"]) == 0, "unexpected begin response")
                first = ticks() - before
                result = guest["finish"](store, row["elapsed"])
                both = ticks() - before
                if measure:
                    require((first, both-first, both) == (row["begin"], row["finish"], row["total"]),
                            "op counts differ between V8 and Wasmtime")
                data = [guest["get"](store, k) for k in range(128)]
                if measure:
                    require(ticks() - start == row["full"] == 18*128 + both, "full cost mismatch")
                require(row["output"] == data, "visible byte mismatch")
                require(result == row["status"] == (EXPECTED[key] if index else 0), "status mismatch")
                require(row["begin"] <= limits["begin"] and row["finish"] <= limits["finish"] and
                        row["total"] <= limits["paired"], "recorded cost escaped the interval")
    cases = {k: [v[-1]["begin"], v[-1]["finish"]] for k, v in records.items()}
    reaches = sorted(name for name, pair in cases.items() if sum(pair) == limits["paired"])
    require(reaches, "no matching witness")
    full = max(v[-1]["full"] for v in records.values())
    require(full == limits["paired"] + 2304, "inconsistent full transfer peak")
    return dict(cases=cases, reaches=reaches, full=full, priming=[records["pass"][0][k] for k in ("begin", "finish")])


def study(kit, devices=False):
    tasks = {}
    for group in (("devices",) if devices else ("examples", "networks", "timed")):
        directory = Path() if group == "examples" else Path(group)
        base = ROOT / directory / "generated" if kit else ROOT / "dist" / directory
        for src in sorted((ROOT / group).glob("*.cw")):
            folder = base / src.stem
            file = folder / "direct.wasm"
            raw = file.read_bytes()
            proof = (folder / "Delivery.lean").read_text(encoding="utf-8")
            claims = thresholds(proof)
            ref = Program((folder / "Timing.lean").read_bytes())
            bad = symbolic_limits(raw, ref, claims)
            witness = concrete(file, claims)
            item = dict(bytes=len(raw), sha256=sha256(raw).hexdigest(),
                        targets=len(ref.states)+len(ref.outputs), **claims, **witness)
            read, write = [sum(v[0] for v in fields.values()) for fields in (ref.inputs, ref.outputs)]
            item["declared"] = dict(puts=read, gets=write, peak=claims["paired"]+12*read+6*write)
            item["saving"] = sum(claims["structural"])-claims["paired"]
            if bad is not None:
                item["outside_range"] = bad
            tasks[src.stem] = item
            print(src.stem, *claims["structural"], "->", claims["paired"], *witness["reaches"], flush=True)
    require(len(tasks) == (1 if devices else 10), "unexpected tasks")
    return dict(tasks=tasks, units="executed opcodes excluding else and end",
                z3=version("z3-solver"), wasmtime=version("wasmtime"),
                guest_scans=len(tasks)*len(EXPECTED)*2*2*2,
                obligations_per_module=["no trap or protocol error", "paired", "finish", "begin with range"],
                controls="begin without the old state range")


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--kit", action="store_true")
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--devices", action="store_true", help="check the extra diagnostic controller")
    args = parser.parse_args()
    archive = RESULT.with_name("rank-paths.json") if args.devices else RESULT
    data = (json.dumps(study(args.kit,args.devices), indent=2, sort_keys=True) + "\n").encode()
    if args.check:
        require(archive.read_bytes() == data, "archived path results differ")
    else:
        archive.write_bytes(data)
