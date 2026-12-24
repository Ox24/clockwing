"""Translation validation of direct.wasm against a trusted CWV1 reference."""
from argparse import ArgumentParser
from hashlib import sha256
from importlib.metadata import version
import json
from pathlib import Path
from zipfile import ZipFile

import wasmtime
import z3 as z

from reference import Program, Spec, bytes_of, read
from wasm import Execution, Module, bv, require

ROOT = Path(__file__).resolve().parents[1]
TIMEOUT_MS = 30_000


class Counterexample(ValueError):
    def __init__(self, obligation, values):
        self.obligation = obligation
        self.values = values
        super().__init__(f"{obligation} differs\n" + json.dumps(values, indent=2, sort_keys=True))


def symbolic(prefix, count):
    return [z.BitVec(f"{prefix}_{i}", 8) for i in range(count)]


def differences(a, b, indices):
    return [a[i] != b[i] for i in indices if not z.eq(a[i], b[i])]


def field_values(actual, reference, fields, base, label):
    values = {}
    for at, (width, *_) in fields.items():
        key = at//4 if base == 384 else at
        values[f"{label}_{key}"] = read(actual, base+at, width)
        bs = [reference[base+at+i] for i in range(width)]
        values[f"expected_{label}_{key}"] = read(bs, 0, width)
    return values


def query(conditions, label):
    solver = z.Solver()
    solver.set(timeout=TIMEOUT_MS)
    solver.add(*conditions)
    result = solver.check()
    if result == z.unknown:
        raise ValueError(f"{label} inconclusive, {solver.reason_unknown()}")
    return solver.model() if result == z.sat else None


class Validation:
    def __init__(self, data, timing):
        self.ref = Program(timing)
        self.module = Module.parse(data, self.ref.n)
        require(self.module.initial == self.ref.expected_data(),
                "initial memory or CWV1 table differs from reference")
        self.proved = []

    def exclude(self, label, bad, values, domain=()):
        witness = query([*domain, z.Or(*bad)], label)
        if witness is not None:
            detail = {k: witness.eval(v, model_completion=True).as_long() for k, v in values.items()}
            raise Counterexample(label, detail)
        self.proved.append(label)

    def accessors(self):
        # Quantify over all pre-call memories, i32 arguments and one arbitrary
        # observer address. An unequal byte anywhere refutes frame equality.
        index, value, observer = z.BitVecs("index value observer", 32)
        memory = z.Array("memory", z.BitVecSort(32), z.BitVecSort(8))
        for name in ("put", "get", "word"):
            args = [index, value] if name == "put" else [index]
            actual = Execution(self.module, name, args, memory)
            expected = memory
            if name == "put":
                ok = z.And(z.ULT(index, 128), z.ULT(value, 256))
                result = z.If(ok, bv(0), bv(-1))
                expected = z.If(ok, z.Store(memory, index, z.Extract(7, 0, value)), memory)
            elif name == "get":
                result = z.If(z.ULT(index, 128), z.ZeroExt(24, memory[index+128]), bv(-1))
            else:
                start = index*4 + 528
                word = z.Concat(*(memory[start+i] for i in (3, 2, 1, 0)))
                result = z.If(z.ULT(index, 7+4*self.ref.n), z.ZeroExt(32, word), bv(-1, 64))
            self.exclude(name, [*actual.traps, actual.result != result,
                                actual.memory[observer] != expected[observer]],
                         dict(index=index, value=value, observer=observer,
                              actual=actual.result, expected=result))

    def refusal(self):
        for name, pending, count in (("begin", 1, 5), ("finish", 0, 1)):
            before = symbolic("pending", 528)
            before[512:516] = bytes_of(bv(pending), 4)
            args = [z.BitVec(f"arg{i}", 32) for i in range(count)]
            actual = Execution(self.module, name, args, before.copy())
            self.exclude(f"refuse_{name}", [*actual.traps, actual.result != -1,
                                           *differences(before, actual.memory, range(528))],
                         dict(actual=actual.result, **{f"arg{i}": v for i, v in enumerate(args)}))

    def transaction(self):
        before = symbolic("before", 528)
        before[512:516] = bytes_of(bv(0), 4)
        domain, seed = [], []
        # Initially and after every finish, unused output and state bytes are
        # zero. The active output bytes and all private scratch are arbitrary.
        for base, size, fields in [(128, 128, self.ref.outputs), (384, 64, self.ref.states)]:
            unused = set(range(size))
            for offset, (width, lo, hi, initial) in fields.items():
                unused.difference_update(range(offset, offset+width))
                if base == 384:
                    old = read(before, base+offset)
                    domain.extend([old >= lo, old <= hi])
                    seed.append(old == initial)
            for i in unused:
                before[base+i] = bv(0, 8)
        args = z.BitVecs("expected received valid age start", 32)
        elapsed = z.BitVec("elapsed", 32)
        ref = Spec(self.ref, before[:128], before[384:448], args, elapsed)
        # Exclude an inconsistent domain or a task that can never accept any
        # initial sample, even with zero time spent before the commit guard.
        initial_scan = [*domain, *seed, *[x == n for x, n in zip(args, [0, 0, 1, 0, 0])],
                        elapsed == 0, ref.status == 0]
        if query(initial_scan, "initial scan") is None:
            raise ValueError("no accepting initial reference scan")
        details = {str(a): a for a in [*args, elapsed]}
        for at, (width, *_) in self.ref.inputs.items():
            details[f"input_{at}"] = read(before, at, width)
        for at in self.ref.states:
            details[f"state_{at//4}"] = read(before, 384+at)
        details["expected_status"] = ref.status
        begin = Execution(self.module, "begin", args, before.copy())
        protected = [*range(256), *range(384, 448)]
        self.exclude("prepare", [*begin.traps, begin.result != 0, read(begin.memory, 512) != 1,
                                 *differences(begin.memory, before, protected)],
                     dict(details, returned=begin.result,
                          trap=z.If(z.Or(*begin.traps), bv(1), bv(0))), domain)

        # The host may replace the whole input at any time between calls.
        pending = begin.memory.copy()
        after_input = symbolic("replacement", 128)
        pending[:128] = after_input
        finish = Execution(self.module, "finish", [elapsed], pending)
        observed = finish.memory
        details["returned"] = finish.result
        self.exclude("status", [*finish.traps, finish.result != ref.status,
                                read(observed, 512) != 0,
                                *differences(observed, after_input, range(128))], details, domain)
        self.exclude("published_image", differences(observed, ref.final, range(128, 256)),
                     dict(details, **field_values(observed, ref.final, self.ref.outputs, 128, "output")),
                     domain)
        self.exclude("retained_state", differences(observed, ref.final, range(384, 448)),
                     dict(details, **field_values(observed, ref.final, self.ref.states, 384, "next")),
                     domain)
        self.exclude("range_preservation", [z.And(ref.status == 0, z.Not(z.And(*ref.invariant)))],
                     details, domain)

    def run(self):
        self.accessors()
        self.refusal()
        self.transaction()
        return dict(slots=self.ref.n, image_sha256=sha256(self.ref.words).hexdigest(),
                    accepting_initial_scan="sat", counterexample_queries={k: "unsat" for k in self.proved})


def validate(data, timing):
    report = Validation(data, timing).run()
    report["wasm_sha256"] = sha256(data).hexdigest()
    return report


def suite(kit=None, network=False, timed=False, blocks=False):
    files = {}
    directory = "networks" if network else "timed" if timed else "blocks" if blocks else ""
    prefix = (f"{directory}/" if directory else "") + "generated/"
    if kit:
        with ZipFile(kit) as archive:
            for info in archive.infolist():
                key = info.filename.split("/", 1)
                if len(key) == 2 and key[1].startswith(prefix) and key[1].endswith("/direct.wasm"):
                    require(info.file_size <= 65536 and key[1] not in files and len(files) < 64,
                            "unexpected kit content")
                    files[key[1]] = archive.read(info)
    results = {}
    sources = ROOT/(directory or "examples")
    # Archives include buildable sources. Use the bundled references until
    # the first rebuild. Comparing a separate ZIP always requires a local
    # build and must never silently use the ZIP's own reference words.
    bundled = kit is None and (ROOT/"SOURCE.txt").is_file() and not (ROOT/"dist").exists()
    local = ROOT/prefix if bundled else ROOT/"dist"
    if directory and not bundled:
        local = local/directory
    for source in sorted(sources.glob("*.cw")):
        name = source.stem
        folder = local/name
        data = files.pop(f"{prefix}{name}/direct.wasm") if kit else (folder/"direct.wasm").read_bytes()
        results[name] = validate(data, (folder/"Timing.lean").read_bytes())
        print(f"{name} passed", flush=True)
    require(results and not files, "unexpected set of modules")
    return dict(z3=z.get_version_string(), wasmtime=version("wasmtime"), controllers=results)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("wasm", nargs="?", type=Path)
    parser.add_argument("timing", nargs="?", type=Path, help="trusted generated Timing.lean")
    parser.add_argument("--kit", type=Path, help="check the offline ZIP against local dist references")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--network", action="store_true", help="use the multi-rate controllers")
    group.add_argument("--timed", action="store_true", help="use the clocked controllers")
    group.add_argument("--blocks", action="store_true", help="use the stateful block examples")
    parser.add_argument("--output", type=Path)
    parser.add_argument("--compare", type=Path)
    args = parser.parse_args()
    if bool(args.wasm) != bool(args.timing) or (args.wasm and (args.kit or args.network or args.timed or args.blocks)):
        parser.error("pass direct.wasm Timing.lean together or omit both to check all examples")
    try:
        if args.wasm:
            results = validate(args.wasm.read_bytes(), args.timing.read_bytes())
        else:
            results = suite(args.kit, args.network, args.timed, args.blocks)
        if args.compare:
            require(json.loads(args.compare.read_bytes()) == results, "saved result differs")
        encoded = json.dumps(results, indent=2, sort_keys=True)
        if args.output:
            args.output.write_bytes((encoded+"\n").encode())
        elif not args.compare:
            print(encoded)
        if args.compare:
            print("Reproduced recorded checks and controller hashes")
    except (ValueError, KeyError, OSError, wasmtime.WasmtimeError, z.Z3Exception) as exc:
        raise SystemExit(f"Validation failed: {exc}") from exc


if __name__ == "__main__":
    main()
