"""Negative controls for translation validation.

The executable mutations preserve the Wasm structure, the CWV1 table and the
control-path counts. A checker that only compares the table cannot see them.
"""
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

import wasmtime as w

from check import ROOT, Counterexample, Validation, validate

BASE = ROOT/"dist/diverter"
DATA = (BASE/"direct.wasm").read_bytes()
TIMING = (BASE/"Timing.lean").read_bytes()


def mutate(pattern, change, data=DATA):
    needle, replacement = bytes.fromhex(pattern), bytes.fromhex(change)
    if len(needle) != len(replacement) or data.count(needle) != 1:
        raise ValueError(f"mutation pattern no longer unique, {pattern}")
    return data.replace(needle, replacement)


# Replace exactly one byte per row. Do not edit the data section.
MUTATIONS = [
    ("reject 255", "put", "20 01 41 ff 01 4b", "20 01 41 ff 01 4f"),
    ("adjacent byte", "get", "20 00 2d 00 80 01", "20 00 2d 00 81 01"),
    ("word stride", "word", "41 02 74 28 02 90 04", "41 01 74 28 02 90 04"),
    ("double begin", "refuse_begin", "28 00 00 04 40 41 7f 0f", "28 00 00 04 40 41 00 0f"),
    ("idle finish", "refuse_finish", "45 04 40 41 7f 0f", "45 04 40 41 00 0f"),
    ("early write", "prepare", "41 80 02 20 0c 3a", "41 80 01 20 0c 3a"),
    ("wrong generation", "status", "20 00 20 01 47 04", "20 00 20 01 46 04"),
    ("deadline -1", "status", "42 b4 01 56", "42 b3 01 56"),
    ("freshness +1", "status", "42 a4 03 56", "42 a5 03 56"),
    ("wrong output", "published_image", "41 80 01 41 80 02 2d", "41 80 01 41 81 02 2d"),
    ("wrong fallback", "published_image", "41 81 01 41 01 3a", "41 81 01 41 00 3a"),
    ("no update", "retained_state", "41 80 03 41 c0 03 28", "41 80 03 41 80 03 28"),
    ("wrong reset", "retained_state", "41 80 03 41 00 36", "41 80 03 41 01 36"),
]


def inspect_counts(files):
    script = """
        const inspect=require('./site/inspector.js');
        const read=require('fs').readFileSync;
        console.log(JSON.stringify(process.argv.slice(1).map(p=>inspect(read(p)))));
    """
    raw = subprocess.check_output(["node", "-e", script, *files], cwd=ROOT)
    return json.loads(raw)


def replay(data, example):
    """Replay the deadline mutant witness on a real guest from cold start."""
    engine = w.Engine()
    store = w.Store(engine)
    fn = w.Instance(store, w.Module(engine, data), []).exports(store)
    for i in range(3):
        if fn["put"](store, i, example[f"input_{i}"]) != 0:
            raise ValueError("input refused")
    stamp = [example[k] for k in ("expected", "received", "valid", "age", "start")]
    if fn["begin"](store, *stamp) != 0:
        raise ValueError("begin refused")
    return fn["finish"](store, example["elapsed"])


def compile_program(source):
    cli = ROOT/"target/release"/("clockwing.exe" if os.name == "nt" else "clockwing")
    with tempfile.TemporaryDirectory() as work:
        path = Path(work)/"task.cw"
        path.write_text(source, encoding="utf-8")
        return [subprocess.check_output([cli, mode, path, ROOT/"profiles/local.host"])
                for mode in ("wasm", "lean")]


class TestValidation(unittest.TestCase):
    def test_equal_counts_different_values(self):
        with tempfile.TemporaryDirectory() as work:
            files = [BASE/"direct.wasm"]
            for i, (name, check, before, after) in enumerate(MUTATIONS):
                with self.subTest(name=name):
                    data = mutate(before, after)
                    self.assertEqual(sum(a != b for a, b in zip(DATA, data)), 1)
                    path = Path(work)/f"changed{i}.wasm"
                    path.write_bytes(data)
                    files.append(path)
                    with self.assertRaises(Counterexample) as caught:
                        validate(data, TIMING)
                    error = caught.exception
                    self.assertEqual(error.obligation, check)
                    if name == "deadline -1":
                        row = error.values
                        self.assertEqual(row["elapsed"], 170)
                        # Either prior value of 'seen' gives the same status.
                        self.assertEqual(replay(DATA, row), row["expected_status"])
                        self.assertEqual(replay(data, row), row["returned"])
                        self.assertNotEqual(row["expected_status"], row["returned"])
            original, *mutants = inspect_counts(files)
            self.assertEqual([original]*len(MUTATIONS), mutants)

    def test_timing_mutations_with_fixed_table_and_identical_counts(self):
        folder = ROOT/"dist/timed/settle"
        data = (folder/"direct.wasm").read_bytes()
        timing = (folder/"Timing.lean").read_bytes()
        variants = [
            ("jitter off by one", "status", "20 04 41 0a 4b", "20 04 41 09 4b"),
            ("allow wrap", "status", "41 7f 46 41 bc 03", "41 7e 46 41 bc 03"),
            ("lost continuity flag", "retained_state", "41 f8 03 41 01 36", "41 f8 03 41 00 36"),
            ("stale flag after reset", "retained_state", "41 b8 03 41 00 36", "41 b8 03 41 01 36"),
            ("work off by one", "status", "42 ea 00 56 72", "42 e9 00 56 72"),
            ("strict duration", "published_image", "20 12 20 0d 4e", "20 12 20 0d 4a"),
            ("last offset", "retained_state", "20 0f 20 09 20 06 1b", "20 05 20 09 20 06 1b"),
        ]
        with tempfile.TemporaryDirectory() as work:
            files = [folder/"direct.wasm"]
            for i, (name, obligation, before, after) in enumerate(variants):
                with self.subTest(name=name):
                    mutant = mutate(before, after, data)
                    path = Path(work)/f"changed{i}.wasm"
                    path.write_bytes(mutant)
                    files.append(path)
                    with self.assertRaises(Counterexample) as caught:
                        validate(mutant, timing)
                    self.assertEqual(caught.exception.obligation, obligation)
                    if i == 0:
                        row = caught.exception.values
                        self.assertEqual(row["start"], 10)
                        # At startup there is no previous generation. Any
                        # satisfying generation here must agree, when active.
                        row.update(input_1=0, input_2=0)
                        self.assertEqual(replay(data, row), row["expected_status"])
                        self.assertEqual(replay(mutant, row), row["returned"])
                        self.assertNotEqual(row["expected_status"], row["returned"])
            original, *mutants = inspect_counts(files)
            self.assertEqual([original]*len(variants), mutants)

    def test_division_trap(self):
        # The normal divisor stays four but a miscompiled local.get supplies
        # the raw input instead. Zero now traps after the source-side guard.
        folder = ROOT/"dist/level"
        data = mutate("20 09 ac 20 0a ac 7f", "20 09 ac 20 05 ac 7f",
                      (folder/"direct.wasm").read_bytes())
        with self.assertRaises(Counterexample) as caught:
            validate(data, (folder/"Timing.lean").read_bytes())
        self.assertEqual(caught.exception.obligation, "prepare")
        self.assertEqual(caught.exception.values["input_0"], 0)
        self.assertEqual(caught.exception.values["trap"], 1)

    def test_wrong_table_or_reference(self):
        with self.assertRaisesRegex(ValueError, "initial memory or CWV1"):
            validate(DATA[:-1]+bytes([1]), TIMING)
        with self.assertRaisesRegex(ValueError, "initial memory or CWV1"):
            validate(DATA, TIMING.replace(b"[827742019, 1000, 180,", b"[827742019, 1000, 181,"))
        with self.assertRaisesRegex(ValueError, "exactly one"):
            validate(DATA, TIMING+TIMING)

    def test_reject_unsupported_valid_wasm(self):
        data = mutate("20 00 41 80 01 4f 04 40 41 7f 0f 0b 20 01",
                      "03 40 0b 41 00 45 04 40 41 7f 0f 0b 20 01")
        with self.assertRaisesRegex(ValueError, "unsupported instruction"):
            Validation(data, TIMING)

    def test_no_accepting_scan(self):
        data, timing = compile_program("""task Dead period 2000 deadline 1000 fresh 1000
input request : bool at 0
output motor : bool at 0 fallback false
write motor = request
ensures result(motor) != request
""")
        with self.assertRaisesRegex(ValueError, "no accepting"):
            validate(data, timing)

    def test_signed_extremes_unaligned_fields_and_swaps(self):
        data, timing = compile_program("""task Mixed period 9000 deadline 6000 fresh 6500
input x : int[-180, 180] at 1
input y : int[-180, 180] at 124
state a : int[-180, 180] = -12
state b : int[-180, 180] = 11
output value : int[-100000,100000] at 3 fallback -713
output ready : bool at 127 fallback true
output last : int[-180,180] at 7 fallback -8
output extreme : int[-2147483648,2147483647] at 11 fallback 2147483647
requires x != -101
let test = x < y || (x == y && x <= 0)
let v = select(test, x*y, (x-y)/-3)
write value = v
write ready = !(x > y) && x >= 0
write last = a
write extreme = select(x <= 0, -2147483648, 2147483647)
next a = b
next b = x
assert x != 77
ensures result(value) == v && y != 111
""")
        self.assertEqual(len(validate(data, timing)["counterexample_queries"]), 10)

    def test_saturated(self):
        source = """task Full period 10000 deadline 10000 fresh 10000
output out : int[-2147483648,2147483647] at 124 fallback -1
"""
        source += "".join(f"let v{i} = {i-200}\n" for i in range(255)) + "write out = v254\n"
        self.assertEqual(validate(*compile_program(source))["slots"], 256)


if __name__ == "__main__":
    unittest.main(verbosity=2)
