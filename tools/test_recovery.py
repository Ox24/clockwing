"""Check per-instance restart, interrupted streams and exact deadline boundaries."""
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
BASE = ROOT / "projects/recovery"
PARALLEL, TX, RX = [BASE / f"{n}.cw" for n in ("parallel", "transmit", "receive")]
DECODER = ROOT / "projects/decoder/decode.cw"
ENCODER = ROOT / "programs/varint.cw"
# source, retained, deadline, binary bytes, begin/finish/joint bounds
APPS = [(PARALLEL, 29, 250, 1994, 170, 75, 245),
        (TX, 52, 150, 2800, 359, 67, 426),
        (RX, 140, 350, 4834, 673, 75, 748),
        (DECODER, 113, 300, 4170, 618, 67, 685)]


class Recovery(unittest.TestCase):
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
                checked = self.cli("check", path, HOST)
                self.assertIn(f"{slots} instructions · 1280 B workspace", checked)
                self.assertIn(f"{response} us / {limit} us deadline", checked)
                source = path.read_text(encoding="utf-8")
                for delta in (0, -1):
                    short = self.write(source.replace(f"deadline {limit}us", f"deadline {response+delta}us"))
                    result = self.cli("check", short, HOST, fail=delta < 0)
                    self.assertIn("response exceeds deadline" if delta else "0 us local slack", result)

    def test_scoped_trace(self):
        output = self.cli("trace", PARALLEL, "parallel(8,9,false,false)", "parallel(15,1,true,false)")
        self.assertEqual([line.split("restart")[-1].strip() for line in output.splitlines()
                          if "restart" in line], ["l.saved = 3", "l.child.prev = 7"])
        lines = self.cli("simulate", RX, HOST, RX.with_suffix(".cwr")).splitlines()
        self.assertEqual(len(lines), 12)
        for i, status in [(4, "Status.Next, change: some(1)"), (7, "Late (fallback, state reset)"),
                          (8, "Status.First, change: none"), (10, "Sequence (fallback, state reset)"),
                          (11, "Status.First, change: none"), (12, "Status.Next, change: some(-8)")]:
            self.assertIn(status, lines[i-1])

    def test_missing_restart(self):
        case = BASE / "gap.cwt"
        self.cli("test", RX, case)
        weakened = self.write(RX.read_text(encoding="utf-8").replace(" restart if status != Status.Next", ""))
        self.assertIn("Postcondition", self.cli("test", weakened, case, fail=True))
        self.cli("refute", weakened, case)
        self.assertEqual(review_case.check(weakened, case, ("receive", "136"))["slot"], 136)
        with self.assertRaises(review.Rejected):
            review_case.check(RX, case, ("receive", "136"))

    def prove(self, args, suffix, namespace, names, extra=(), link=None):
        source = self.cli("verify", *args, "--lean").encode()
        addition = suffix.read_bytes()
        if link:
            addition = b"open GroupProof.Document2\n"+addition+b"\n"+link.read_bytes()
        proc = subprocess.run(["lean", "--tstack=65536", "-j1", "--stdin"], cwd=ROOT,
                              input=source+b"\n"+addition, capture_output=True, timeout=2700)
        log = proc.stdout + proc.stderr
        self.assertEqual(proc.returncode, 0, log[-2400:])
        programs.check_axioms(log, [namespace+"."+s for s in names.split()]+list(extra))

    def test_nested_state(self):
        self.prove([PARALLEL], BASE/"Parallel.lean.inc", "Restart",
                   "exact_source history sibling every_history")

    def test_receiver(self):
        self.prove([TX, "--with", RX], BASE/"Receiver.lean.inc", "Receiver",
                   "exact_source first_publication first_difference hold ambiguous "
                   "first_after_fault two_periods every_history generations aliases no_bound",
                   ("Sender.emitted", "RecoveryLink.endpoints", "RecoveryLink.exact",
                    "RecoveryLink.interval", "RecoveryLink.deliver", "RecoveryLink.outside",
                    "RecoveryLink.bounds", "RecoveryLink.received", "RecoveryLink.composed"),
                   link=BASE/"Link.lean.inc")

    def test_round_trip(self):
        self.prove([ENCODER, "--with", DECODER], DECODER.with_name("RoundTrip.lean.inc"),
                   "Codec", "encoder decoder encoded_word recovers round_trip")

    @unittest.skipUnless(FULL, "include native verification and independent binary review with --full")
    def test_guests(self):
        for path, _, _, size, begin, finish, joint in APPS:
            with self.subTest(path=path):
                directory = self.work / path.stem
                profile = BASE/"receiver.host" if path == RX else HOST
                self.cli("verify", path, profile, "--emit", directory)
                receipt = review.review(path, profile, directory/"program.wasm")
                self.assertEqual(receipt["sizes"]["binary"], size)
                self.assertEqual(receipt["opcodes"], dict(begin=begin, finish=finish, joint=joint))
                if path == RX:
                    baseline = self.work/"zero.wasm"
                    self.cli("wasm", RX, HOST, baseline)
                    local, linked = baseline.read_bytes(), (directory/"program.wasm").read_bytes()
                    self.assertEqual(len(local), len(linked))
                    self.assertEqual([(a,b) for a,b in zip(local,linked) if a != b], [(0,244)])
                    offset = next(i for i, (a, b) in enumerate(zip(local, linked)) if a != b)
                    with self.assertRaisesRegex(review.Rejected, f"encoded binary differs at byte {offset} "):
                        review.review(RX, profile, baseline)


if __name__ == "__main__":
    unittest.main(argv=[s for s in sys.argv if s not in ("--kit", "--full")], verbosity=2)
