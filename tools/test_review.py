"""Positive and negative controls for the checker that does not trust Rust.

The CLI is used only to manufacture test inputs. All review outcomes come
from the same static script in tools/Review.lean as for an external file.
"""
from pathlib import Path
import os
import subprocess
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import review

ROOT = review.ROOT
CLI = ROOT/"target/release"/("clockwing.exe" if os.name=="nt" else "clockwing")
TASK = """block Once
input active : bool
state previous : bool = false
output pulse : bool
requires active
next previous = active
write pulse = active && !previous
ensures !result(pulse) || active
end

task Read period 500 deadline 150 fresh 150
input armed : bool at 0
output gate : bool at 0 fallback false
requires armed
use trigger = Once(active = armed)
write gate = trigger.pulse
"""
HOST = (ROOT/"profiles/local.host").read_text(encoding="utf-8")


class Check(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        review.prepare()
        cls.folder = TemporaryDirectory()
        cls.addClassCleanup(cls.folder.cleanup)
        cls.root = Path(cls.folder.name)
        cls.unit = cls.root/"instance.cw"
        cls.profile = cls.root/"host.host"
        cls.file = cls.root/"unit.wasm"

    def write(self,task=TASK,host=HOST,build=True):
        self.unit.write_bytes(task.encode("utf-8"))
        self.profile.write_bytes(host.encode("utf-8"))
        if build:
            data = subprocess.check_output([CLI,"wasm",self.unit,self.profile],cwd=ROOT)
            self.file.write_bytes(data)
        return self.file.read_bytes()

    def check(self,example="0,1"):
        return review.review(self.unit,self.profile,self.file,example)

    def test_timeout_is_inconclusive(self):
        self.write()
        expired = subprocess.TimeoutExpired("lean", review.REVIEW_TIMEOUT)
        with patch.object(review, "run_lean", side_effect=expired) as call:
            # A timeout must not count as a rejection in negative tests.
            with self.assertRaises(subprocess.TimeoutExpired):
                self.check()
            self.assertEqual(call.call_args.kwargs["timeout"], review.REVIEW_TIMEOUT)
            with patch.object(review, "prepare"), patch("sys.argv", [
                    "review.py", str(self.unit), str(self.profile), str(self.file), "--json"]):
                with self.assertRaisesRegex(SystemExit, "NOT VERIFIED\\nOffline proof check"):
                    review.main()

    def test_external_witness_and_source_identity(self):
        data = self.write()
        report = self.check("10,1")
        self.assertEqual(report["theorem"],"Review.result")
        # No assumption can prove an initialization witness for a rejected input.
        with self.assertRaisesRegex(review.Rejected,"FirstScan|example|decide"):
            self.check(None)
        hostile = "# /- -/ #eval panic! \"ignored\" π ⟩\r\n"
        source = hostile + TASK.replace("trigger","localTrigger").replace("\n","\r\n")
        self.assertEqual(data,self.write(source,HOST.replace("1536","1280")))
        other = self.check()
        self.assertNotEqual(report["sha256"]["profile"], other["sha256"]["profile"])
        self.assertNotEqual(report["sha256"]["source"], other["sha256"]["source"])
        self.assertEqual(report["sha256"]["binary"], other["sha256"]["binary"])

    def test_valid_controller_wrong_file(self):
        self.write()
        self.write(TASK.replace("previous : bool = false","previous : bool = true"),build=False)
        with self.assertRaisesRegex(review.Rejected,"decide|encode"):
            self.check()
        self.write(host=HOST.replace("commit 10","commit 9"),build=False)
        with self.assertRaisesRegex(review.Rejected,"decide|encode"):
            self.check()

    def test_valid_bytecode_with_invalid_call(self):
        # The same requirements, with no task-level assumption, produce an
        # assertion violation. The supplied sample still passes the scan.
        self.write(TASK.replace("requires armed\n",""))
        with self.assertRaisesRegex(review.Rejected,"omega|unsolved|goals"):
            self.check()

    def test_false_assumption_and_budget(self):
        self.write(TASK.replace("requires armed","requires false"))
        with self.assertRaisesRegex(review.Rejected,"FirstScan|example|decide"):
            self.check()
        self.write(host=HOST.replace("1536","1279"),build=False)
        with self.assertRaisesRegex(review.Rejected,"schedule"):
            self.check()

    def test_changed_binary_and_unreachable_bad_definition(self):
        program=bytearray(self.write())
        for change, index in ((program[:-1], len(program)-1), (program+b"\x00", len(program))):
            self.file.write_bytes(change)
            with self.assertRaisesRegex(review.Rejected, f"encoded binary differs at byte {index} "):
                self.check()
        program[0] ^= 32
        self.file.write_bytes(program)
        with self.assertRaisesRegex(review.Rejected, "encoded binary differs at byte 0 "):
            self.check()
        self.write("block Spare\noutput z : bool\nwrite z = 34\nend\n"+TASK,build=False)
        with self.assertRaisesRegex(review.Rejected,"cannot read controller"):
            self.check()

    def test_log_and_file_bounds(self):
        self.write()
        self.unit.write_bytes(b"#"*65537)
        with self.assertRaisesRegex(review.Rejected,"65536"):
            self.check()
        for bad in ["","'Review.config' depends on axioms: [sorryAx]",
                    "'Review.code' does not depend on any axioms\n"*2]:
            with self.assertRaises(review.Rejected):
                review.evidence(bad)

    def test_input_substitution_is_not_executed(self):
        self.write()
        proof = self.root/"proof.lean"
        proof.write_bytes(b"import Lean\n#eval IO.println \"FOREIGN CONTENT EXECUTED\"\n")
        for cmd,args in [("attest",[self.file]),("expand",[])]:
            p = subprocess.run([CLI,cmd,self.unit,self.profile,*args,"--check",proof],
                               capture_output=True,timeout=10)
            self.assertNotEqual(p.returncode,0)
            self.assertIn(b"No supplied proof text was run", p.stdout+p.stderr)
            self.assertNotIn(b"FOREIGN CONTENT EXECUTED", p.stdout+p.stderr)


if __name__=="__main__":
    unittest.main(verbosity=2)
