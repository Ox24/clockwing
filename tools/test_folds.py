"""Check typed folds, their applications, failures and exact local deadlines."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

import programs
import review
import review_case
import review_library

ROOT = review.ROOT
KIT = "--kit" in sys.argv
FULL = "--full" in sys.argv
CLI = ROOT / ("" if KIT else "target/release") / ("clockwing.exe" if os.name == "nt" else "clockwing")
HOST = ROOT / "profiles/local.host"
BASE = ROOT / "projects/fold"
MINIMUM, DECIMAL, ADVANCE = [BASE / f"{n}.cw" for n in ("cheapest", "decimal", "advance")]
# Source, slots, local response, bytes, begin/finish/joint opcodes.
APPS = [(MINIMUM, 123, 276, 4076, 579, 55, 634),
        (DECIMAL, 24, 78, 2168, 310, 49, 359),
        (ADVANCE, 135, 300, 9831, 2245, 49, 2294)]


class Folds(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        review_library.prepare()
        review_case.prepare()
        review.prepare()

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name)

    def cli(self, *args, fail=False):
        result = subprocess.run([CLI, *args], cwd=self.work, env=review.cli_env(),
                                capture_output=True, timeout=2400)
        out = (result.stdout + result.stderr).decode("utf-8").replace("\r\n", "\n")
        self.assertEqual(result.returncode, int(fail), (args, out[:600], out[-300:]))
        return out

    def write(self, text, name="sample.cw"):
        path = self.work / name
        path.write_bytes(text.encode("utf-8"))
        return path

    def test_examples(self):
        for path, slots, limit, *_ in APPS:
            with self.subTest(path=path):
                self.cli("test", path, path.with_suffix(".cwt"))
                response = 30 + 2 * slots
                self.assertEqual(limit, response)
                checked = self.cli("check", path, HOST)
                self.assertIn(f"{slots} instructions · 1280 B workspace", checked)
                self.assertIn(f"{response} us / {limit} us deadline", checked)
                source = path.read_text(encoding="utf-8")
                for delta in (0, -1):
                    short = self.write(source.replace(f"deadline {limit}us", f"deadline {response+delta}us"))
                    result = self.cli("check", short, HOST, fail=delta < 0)
                    self.assertIn("response exceeds deadline" if delta else "0 us local slack", result)

    def test_order(self):
        for count in range(5):
            out = self.cli("trace", MINIMUM, f"cheapest([7, -1, -1, -4], {count})")
            steps = [line.split("best = ")[1] for line in out.splitlines() if "best = " in line]
            expected = ["none (seed)", "some(Pick { at: 0, cost: 7 })",
                        "some(Pick { at: 1, cost: -1 })", "some(Pick { at: 1, cost: -1 })",
                        "some(Pick { at: 3, cost: -4 })"]
            self.assertEqual(steps, expected[:count+1])

    def test_first_minimum(self):
        case = BASE / "tie.cwt"
        self.cli("test", MINIMUM, case)
        last = self.write(MINIMUM.read_text(encoding="utf-8").replace("costs[i] < p.cost",
                                                                     "costs[i] <= p.cost"))
        self.assertIn("Postcondition", self.cli("test", last, case, fail=True))
        self.cli("refute", last, case)
        proof = review_case.check(last, case)
        self.assertEqual(proof["slot"], 122)
        with self.assertRaises(review.Rejected):
            review_case.check(MINIMUM, case)

    def test_source_meaning(self):
        script = self.cli("verify", DECIMAL, "--with", ADVANCE, "--lean").encode()
        extra = (BASE / "Meaning.lean.inc").read_bytes()
        proc = subprocess.run(["lean", "--tstack=65536", "-j1", "--stdin"], cwd=ROOT,
                              input=script+b"\n"+extra, capture_output=True, timeout=2700)
        log = proc.stdout + proc.stderr
        self.assertEqual(proc.returncode, 0, log[-2400:])
        programs.check_axioms(log, ["FoldMeaning."+s for s in ("digits_back","decimal","count","advance")])

    @unittest.skipUnless(FULL, "include native verification and independent binary review with --full")
    def test_guests(self):
        for path, _, _, size, begin, finish, joint in APPS:
            with self.subTest(path=path):
                directory = self.work / path.stem
                self.cli("verify", path, HOST, "--emit", directory)
                receipt = review.review(path, HOST, directory/"program.wasm")
                self.assertEqual(receipt["sizes"]["binary"], size)
                self.assertEqual(receipt["opcodes"], dict(begin=begin, finish=finish, joint=joint))


if __name__ == "__main__":
    unittest.main(argv=[s for s in sys.argv if s not in ("--kit", "--full")], verbosity=2)
