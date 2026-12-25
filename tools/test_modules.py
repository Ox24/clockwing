"""Exercise call-site resolution and the original-source proof boundary."""
from hashlib import sha256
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
FEATURES = ROOT / "projects/features"
HOST = ROOT / "profiles/local.host"
KIT = "--kit" in sys.argv
CLI = ROOT / ("" if KIT else "target/release") / ("clockwing.exe" if os.name == "nt" else "clockwing")


class Modules(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        review.prepare()
        review_case.prepare()
        review_library.prepare()

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name)

    def cli(self, *args, fail=False):
        result = subprocess.run([CLI, *args], cwd=self.work, env=review.cli_env(),
                                capture_output=True, timeout=1200)
        out = (result.stdout + result.stderr).decode("utf-8").replace("\r\n", "\n")
        self.assertEqual(result.returncode, int(fail), (args, out[:600], out[-300:]))
        return out

    def write(self, name, text):
        path = self.work / name
        path.write_bytes(text.encode("utf-8"))
        return path

    def test_feature_interface_and_admission(self):
        project = FEATURES / "app.cwp"
        result = self.cli("test", project, FEATURES / "features.cwt")
        self.assertIn("9 checks", result)
        all_units = self.cli("verify", project)
        self.assertIn("LibraryProof.verified", all_units)
        checked = review_library.check(project, ["Peak.measure[2]=1,-2", "Travel.normalize=-128"])
        expect = ["Peak.normalize", *(f"Peak.measure[{n}]" for n in range(2, 5)),
                  "Travel.normalize", *(f"Travel.measure[{n}]" for n in range(2, 5)),
                  *(f"summarize[{n}]" for n in range(2, 5))]
        self.assertEqual([x["name"] for x in checked["definitions"]], expect)
        for key in expect:
            self.assertIn(key, all_units)
        output = self.work / "checked"
        proof = self.cli("verify", project, HOST, "--emit", output)
        self.assertIn("196 us / 200 us", proof)
        self.assertIn("ProjectProof.verified", proof)
        found = review.review(project, HOST, output / "program.wasm")
        self.assertEqual(found["theorem"], "Review.project")
        for f in ("peak.cw", "travel.cw", "main.cw"):
            self.assertEqual(found["sha256"][f], sha256((FEATURES / f).read_bytes()).hexdigest())

    def test_stronger_client_requirement(self):
        spec = (FEATURES / "Specification.lean.inc").read_bytes()
        src = FEATURES / "app.cwp"
        result = self.cli("test", src, FEATURES / "plateau.cwt")
        self.assertIn("1 check", result)
        proof = self.cli("verify", src, "--lean").encode()
        programs.check_proof(proof, spec, "Features", ("absolute", "translate", "exact_source"))
        for path in ("app.cwp", "peak.cw", "travel.cw"):
            (self.work / path).write_bytes((FEATURES / path).read_bytes())
        main = (FEATURES / "main.cw").read_bytes()
        before = b"return Features { peak: peak[N](xs), travel: travel[N](xs) };"
        after = (b"let path = travel[N](xs);\n"
                 b"    return Features { peak: peak[N](xs), travel: if xs[0] == xs[1] { 0 } else { path } };")
        self.assertEqual(main.count(before), 1)
        (self.work / "main.cw").write_bytes(main.replace(before, after))
        mutant = self.work / "app.cwp"
        self.assertIn("9 checks", self.cli("test", mutant, FEATURES / "features.cwt"))
        self.assertIn("204 us / 200 us", self.cli("check", mutant, HOST, fail=True))
        self.assertIn("travel: 0", self.cli("test", mutant, FEATURES / "plateau.cwt", fail=True))
        marker = b"-- End of shared specification."
        self.assertEqual(spec.count(marker), 1)
        diff = spec.split(marker)[0] + (FEATURES / "Mutant.lean.inc").read_bytes()
        base = self.cli("verify", mutant, "--lean").encode()
        programs.check_proof(base, diff, "Features", ("missed_change",))

    def test_unused_private_contract_is_checked(self):
        src = self.write("unused.cw", """
module M {
    fn hidden(x: bool) -> bool ensures { result == x } { return !x; }
    export fn public(x: bool) -> bool { return x; }
}
import M.public as echo;
entry echo every 2ms deadline 200us fallback false;
""")
        self.assertIn("Origin.from_source", self.cli("verify", src, HOST))
        refused = self.cli("verify", src, "--save-case", "unavailable.cwt", fail=True)
        self.assertIn("private helper", refused)
        self.assertFalse((self.work / "unavailable.cwt").exists())
        with self.assertRaises(review.Rejected):
            review_library.check(src, [])
        self.assertIn("private", self.cli("eval", src, "M.hidden(true)", fail=True))

    def test_dependency_changes_even_when_the_guest_is_unchanged(self):
        project = self.write("app.cwp", "source lib.cw\nsource main.cw\n")
        main = self.write("main.cw", """import M.public as use;
entry use[1] sporadic 5ms deadline 200us fallback false;
""")
        body = """module M {
    fn hidden(x:bool)->bool {return !x;}
    export fn public[N in 1..=2](x:bool)->bool {return hidden(x);}
}
"""
        library = self.write("lib.cw", body)
        saved = self.work / "evidence"
        self.assertIn("ProjectProof.verified", self.cli("verify", project, HOST, "--emit", saved))
        guest, proof = saved / "program.wasm", saved / "Origin.lean"
        self.assertEqual(review.review(project, HOST, guest)["theorem"], "Review.project")
        self.assertIn("ProjectProof.verified", self.cli("attest", project, HOST, guest, "--check", proof))
        library.write_bytes(body.replace("hidden", "invert").encode())
        fresh = self.work / "renamed.wasm"
        raw = subprocess.check_output([CLI, "wasm", project, HOST], cwd=self.work, timeout=60)
        fresh.write_bytes(raw)
        self.assertEqual(raw, guest.read_bytes())
        refusal = self.cli("attest", project, HOST, guest, "--check", proof, fail=True)
        self.assertIn("differs", refusal)
        self.assertEqual(review.review(project, HOST, fresh)["sha256"]["lib.cw"],
                         sha256(library.read_bytes()).hexdigest())
        library.write_bytes(body.replace("!x", "x").encode())
        with self.assertRaises(review.Rejected):
            review.review(project, HOST, guest)
        self.cli("attest", project, HOST, guest, fail=True)
        library.write_bytes(body.encode())
        main.write_bytes(main.read_bytes().replace(b"M.public", b"M.hidden"))
        why = self.cli("check", project, fail=True)
        self.assertIn("private helper", why)
        self.assertIn("main.cw:1", why)
        with self.assertRaises(review.Rejected):
            review.review(project, HOST, guest)

    def test_alias_and_qualified_calls_reproduce_the_same_failure(self):
        p = self.write("fail.cw", """
module M {
    fn hidden(x:bool)->bool ensures {result == x} {return !x;}
    export fn apply[N in 1..=2](x:bool)->bool {return hidden(x);}
}
import M.apply as toggle;
""")
        c = self.work / "replay.cwt"
        self.cli("explore", p, "toggle[2]", "--save-case", c, fail=True)
        self.assertIn("accept M.apply[2]", c.read_text())
        self.assertIn("CaseProof.refuted", self.cli("refute", p, c))
        original = review_case.check(p, c)
        self.assertEqual(original["function"], "M.apply[2]")
        alias = self.write("alias.cwt", c.read_text().replace("M.apply[2]", "toggle[2]"))
        self.assertIn("CaseProof.refuted", self.cli("refute", p, alias))
        self.assertEqual(review_case.check(p, alias)["slot"], original["slot"])
        private = self.write("private.cwt", "test nope {accept M.hidden(false);}")
        with self.assertRaises(review.Rejected):
            review_case.check(p, private)
        self.cli("refute", p, private, fail=True)

    def test_key_lengths_and_untrusted_arguments(self):
        a, b = "A" * 48, "b" * 48
        spelling = a + "." + b + "[128]"
        key = 1
        for char in spelling:
            key = key * 128 + ord(char)
        self.assertEqual(review_library.units_name(key), spelling)
        src = self.write("long.cw", "module " + a + " { export fn " + b +
                         "[N in 128..=128](x:bool)->bool {return x;} }")
        only = review_library.check(src, [spelling + "=1"])["definitions"]
        self.assertEqual([i["name"] for i in only], [spelling])
        for bad in ["A.b.c", ".f", "A.", "A.b[0]", a + "A.f", "A." + b + "b", "A.f; x", "A.f\n"]:
            with self.assertRaises(review.Rejected):
                review_library.initial_values([bad + "=1"])


if __name__ == "__main__":
    if KIT:
        sys.argv.remove("--kit")
    unittest.main()
