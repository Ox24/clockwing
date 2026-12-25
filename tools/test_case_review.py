"""Positive and adversarial tests of the independent counterexample reviewer."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

import programs
import review
import review_case

BASE = review.ROOT
HERE = BASE / "projects/window"
CASE = HERE / "sequence.cwt"


class ReviewCases(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        review_case.prepare()

    def setUp(self):
        work = tempfile.TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.root = Path(work.name)

    def write(self, name, text):
        path = self.root / name
        path.write_bytes(text.encode("utf-8"))
        return path

    def test_exact_history_is_necessary(self):
        before = HERE / "broken.cw"
        found = review_case.check(before, CASE, ("push", "10"))
        self.assertIn("ReviewCase.refuted", found["theorems"])
        with self.assertRaises(review.Rejected):
            review_case.check(before, CASE, ("push", "9"))
        with self.assertRaises(review.Rejected):
            review_case.check(HERE / "fixed.cw", CASE)
        text = CASE.read_text(encoding="utf-8")
        for changed in [
            text.replace("accept push(true);", "", 1),
            text.replace("push(false)", "push(true)"),
            text.replace("accept push(false);", "refuse push(false);"),
            text.replace("accept push(false);", "expect push(false) == false;"),
            text.replace("push(true)", "push(1)", 1),
            text.replace("accept push(false);", "accept push(false); accept push(false);"),
            text + "test later { accept push(false); }",
            text + "import Lean",
        ]:
            with self.subTest(suite=changed), self.assertRaises(review.Rejected):
                review_case.check(before, self.write("case.cwt", changed))

    def test_a_rejected_precondition_is_not_a_counterexample(self):
        program = self.write("bad.cw", "fn take(x:i16)->i16 requires {x>0} ensures {result>0} {return x;}")
        for arg in ["0", "-1", "32768", "1 + 1", "1"]:
            case = self.write("input.cwt", f"test one {{accept take({arg});}}")
            with self.subTest(arg=arg), self.assertRaises(review.Rejected):
                review_case.check(program, case)

    def test_typed_calls_name_one_instance_and_one_obligation(self):
        program = self.write("fail.cw", """
enum Message { Flag(bool?), Empty }
struct Pair { label: i8, entries: [Message;2] }
fn check[N in 1..=2](x: Pair)->i8 {
    for i in 0..N {
        assert match x.entries[i] { Message.Flag(b) => b == some(true), Message.Empty => true };
    }
    return x.label;
}
""")
        cases = []
        for args in ["Message.Flag(none(bool)), Message.Flag(none(bool))",
                     "Message.Flag(some(true)), Message.Flag(some(false))"]:
            text = "test one { accept check[2](Pair { label: -128, entries: [" + args + "] }); }"
            path = self.write("typed.cwt", text)
            row = review_case.check(program, path)
            self.assertEqual(row["function"], "check[2]")
            cases.append(row["slot"])
            with self.assertRaises(review.Rejected):
                review_case.check(program, self.write("typed.cwt", text.replace("-128", "-129")))
        self.assertLess(cases[0], cases[1])
        with self.assertRaises(review.Rejected):
            review_case.check(program, self.write("typed.cwt", text.replace("[2]", "[1]")))

    def test_original_project_and_helper_are_in_the_claim(self):
        manifest = self.write("app.cwp", "source helper.cw\r\nsource app.cw\r\n")
        helper = "fn valid(x:u8)->u8 requires {x!=0} {return x;}"
        self.write("helper.cw", helper)
        self.write("app.cw", "fn send(x:u8)->u8 {return valid(x);}")
        test = self.write("case.cwt", "test fail {accept send(0);}")
        receipt = review_case.check(manifest, test, ("send", "3"))
        self.assertIn("ReviewCase.project", receipt["theorems"])
        self.assertEqual(set(receipt["files"]), {"manifest", "app.cw", "helper.cw"})
        self.write("helper.cw", helper.replace("requires {x!=0}", ""))
        with self.assertRaises(review.Rejected):
            review_case.check(manifest, test)

    def test_report_requires_the_exact_kernel_declarations(self):
        heading = "Failure 505248232 10 from 286 source bytes and 145 test bytes."
        log = heading+"\n'ReviewCase.reproduced' depends on axioms: [propext, Quot.sound]\n" \
                      "'ReviewCase.refuted' depends on axioms: [propext]\n"
        self.assertEqual(review_case.evidence(log, 286, 145), ("push", 10))
        for bad in [log.replace(" 10 ", " 256 "), log.replace("286", "285"), log.replace("145", "146"),
                    log.replace("Quot.sound", "sorryAx"), log.replace(".refuted", ".reproduced"),
                    log+heading, log.split("\n", 1)[1], log+"warning: unchecked", log+"unknown", ""]:
            with self.subTest(report=bad), self.assertRaises(review.Rejected):
                review_case.evidence(bad, 286, 145)
        with self.assertRaises(review.Rejected):
            review_case.evidence(log, 286, 145, project=True)


class Commands(unittest.TestCase):
    """Check the shipped native CLI alongside the separate reader."""
    @classmethod
    def setUpClass(cls):
        name = "clockwing.exe" if os.name == "nt" else "clockwing"
        cls.cli = BASE / ("" if KIT else "target/release") / name

    def cli_run(self, *args, fail=False):
        result = subprocess.run([self.cli, *args], cwd=self.work, env=review.cli_env(),
                                capture_output=True, timeout=1200)
        self.assertEqual(result.returncode, int(fail), (args, result.stderr[:800]))
        if fail:
            self.assertEqual(result.stdout, b"")
        return (result.stdout + result.stderr).decode("utf-8").replace("\r\n", "\n")

    def test_initialized_histories_and_declared_cells_are_different_claims(self):
        with tempfile.TemporaryDirectory() as work:
            self.work = Path(work)
            fixed = HERE / "rails.cw"
            path = self.work / "no-case.cwt"
            for mode in ["explore", "verify"]:
                report = self.cli_run(mode, fixed, "--save-case", path, fail=True)
                self.assertIn("no successful call history", report)
                self.assertIn("states visited 2, transitions tried 4", report)
                self.assertFalse(path.exists())
            self.assertIn("2 reachable states · 4 transitions", self.cli_run("prove", fixed))
            broken = self.work / "wrong-rails.cw"
            broken.write_bytes(fixed.read_bytes().replace(b"negative = !bit;", b"negative = bit;"))
            found = self.cli_run("explore", broken, "--save-case", path, fail=True)
            self.assertIn("Reproduced from initialization in 2 calls", found)
            self.assertIn("2 checks", self.cli_run("test", fixed, path))
            review_case.prepare()
            # This is a fixed proof from the trusted checkout. It must reject
            # the changed data as well as establish both claims on the original.
            for src in (fixed, broken):
                env = dict(os.environ, CW_SOURCE=str(src), CW_ARG_COUNT="0")
                result = subprocess.run(["lake", "env", "lean", "--tstack=65536", "-j1", HERE / "Rails.lean"],
                                        env=env, cwd=BASE, stdout=subprocess.PIPE,
                                        stderr=subprocess.STDOUT, timeout=600)
                if src == broken:
                    self.assertNotEqual(result.returncode, 0)
                    self.assertIn(b"error:", result.stdout)
                else:
                    self.assertEqual(result.returncode, 0, result.stdout[-2000:])
                    programs.check_axioms(result.stdout, ["Rails." + name for name in
                                          ("parsed", "ready", "named", "declared_fails", "every_history", "no_case")])

    def test_every_history(self):
        """Check both the implementation theorem and a plausible specification gap."""
        with tempfile.TemporaryDirectory() as work:
            self.work = Path(work)
            fixed = HERE / "fixed.cw"
            results = HERE / "results.cwt"
            spec = (HERE / "Behavior.lean.inc").read_bytes()
            self.assertIn("9 checks", self.cli_run("test", fixed, results))
            for source in (fixed, HERE / "specified.cw"):
                base = self.cli_run("verify", source, "--lean").encode()
                programs.check_proof(base, spec, "Window", ("exact_source", "history", "every_history"))
            # Breaking only the state transition escapes the single-call clause
            # and the captured regression, but changes a reachable output.
            original = fixed.read_bytes()
            self.assertEqual(original.count(b"older = recent;"), 1)
            mutant = self.work / "wrong-state.cw"
            mutant.write_bytes(original.replace(b"older = recent;", b"older = false;"))
            self.assertIn("3 checks", self.cli_run("test", mutant, CASE))
            self.assertIn("expected true, got false", self.cli_run("test", mutant, results, fail=True))
            base = self.cli_run("verify", mutant, "--lean").encode()
            marker = b"-- End of shared specification."
            self.assertEqual(spec.count(marker), 1)
            negative = spec.split(marker)[0] + (HERE / "Mutant.lean.inc").read_bytes()
            programs.check_proof(base, negative, "Window", ("lost_sample",))

    def test_specification_and_deadline(self):
        with tempfile.TemporaryDirectory() as work:
            self.work = Path(work)
            fixed, strong = HERE / "fixed.cw", HERE / "specified.cw"
            host = BASE / "profiles/local.host"
            weak = self.cli_run("contract", fixed, "--finite")
            self.assertIn("8 admitted contexts · 32 permitted assignments · 64 evaluations", weak)
            self.assertIn("Different · next", self.cli_run("contract", fixed, "--state", "--finite"))
            complete = self.cli_run("contract", strong, "--state", "--finite")
            self.assertIn("8 admitted contexts · 8 permitted assignments · 64 evaluations", complete)
            self.assertIn("Determinacy.determined", self.cli_run("contract", strong, "--state", "--require-unique"))
            self.assertIn("9 checks", self.cli_run("test", strong, HERE / "results.cwt"))
            self.assertIn("Origin.from_source", self.cli_run("verify", strong, host))
            for path, limit in [(fixed, 54), (strong, 62)]:
                report = self.cli_run("check", path, host)
                self.assertIn(f"{limit} us / 200 us", report)
                for deadline in [limit - 1, limit, 60]:
                    short = self.work / path.name
                    short.write_bytes(path.read_bytes().replace(b"200us", str(deadline).encode() + b"us"))
                    log = self.cli_run("check", short, host, fail=deadline < limit)
                    self.assertIn(f"{limit} us / {deadline} us", log)
            # Exact same state mutation that slipped through the weaker clause.
            path = self.work / "wrong-shift.cw"
            path.write_bytes(strong.read_bytes().replace(b"older = recent;", b"older = false;"))
            reason = self.cli_run("explore", path, "--save-case", "shift.cwt", fail=True)
            self.assertIn("after(older) == recent", reason)
            self.assertIn("Postcondition", self.cli_run("test", path, "shift.cwt", fail=True))
            self.assertIn("2 checks", self.cli_run("test", strong, "shift.cwt"))

    def test_capture_compare_and_repair(self):
        with tempfile.TemporaryDirectory() as work:
            self.work = Path(work)
            before, after = HERE / "broken.cw", HERE / "fixed.cw"
            host = BASE / "profiles/local.host"
            for run in [("explore", before), ("verify", before), ("verify", before, host)]:
                path = self.work / "sample.cwt"
                log = self.cli_run(*run, "--save-case", path, fail=True)
                self.assertIn("Reproduced from initialization in 3 calls", log)
                self.assertEqual(path.read_bytes(), CASE.read_bytes())
                path.unlink()
            self.assertIn("Postcondition", self.cli_run("test", before, CASE, fail=True))
            self.assertIn("3 checks", self.cli_run("test", after, CASE))
            path = self.work / "Case.lean"
            script = self.cli_run("refute", before, CASE, "--lean")
            path.write_bytes(script.encode())
            self.assertIn("CaseProof.refuted", self.cli_run("refute", before, CASE, "--check", path))
            for bad in [script.replace("def slot : Nat := 10", "def slot : Nat := 9"),
                        script + '#eval IO.println "unexpected"\n']:
                path.write_bytes(bad.encode())
                refusal = self.cli_run("refute", before, CASE, "--check", path, fail=True)
                self.assertIn("differs from the regenerated proof", refusal)
            self.assertIn("satisfies its obligations", self.cli_run("refute", after, CASE, fail=True))
            self.assertIn("LibraryProof.verified", self.cli_run("verify", after, "--save-case", "unused.cwt"))
            self.assertFalse((self.work / "unused.cwt").exists())
            self.assertIn("Origin.from_source", self.cli_run("verify", after, host))
            short = self.work / "short.cw"
            short.write_text(after.read_text().replace("200us", "53us"), encoding="utf-8")
            self.assertIn("54 us / 53 us", self.cli_run("verify", short, host, "--save-case", "late.cwt", fail=True))
            self.assertFalse((self.work / "late.cwt").exists())


KIT = "--kit" in sys.argv
if __name__ == "__main__":
    if KIT:
        sys.argv.remove("--kit")
    unittest.main()
