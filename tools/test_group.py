"""Grouped functional checks and the separate deployment boundary."""
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

import programs
import review
import review_group as group

ROOT = review.ROOT
KIT = "--kit" in sys.argv
FULL = "--full" in sys.argv
CLI = ROOT / ("" if KIT else "target/release") / ("clockwing.exe" if os.name == "nt" else "clockwing")
HOST = ROOT / "profiles/local.host"
HERE = ROOT / "projects/wire"
PIXEL, ELAPSED = HERE/"pixel.cwp", HERE/"elapsed.cwp"
PAIR = ("verify",PIXEL,"--with",ELAPSED)
SINGLE = "fn one(x:u8)->u8 { return x; }\n"


class Group(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        group.prepare()
        if FULL:
            review.prepare()

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name)

    def cli(self, *args, fail=False):
        result = subprocess.run([CLI, *args], cwd=self.work, env=review.cli_env(),
                                capture_output=True, timeout=2400)
        out = (result.stdout + result.stderr).decode("utf-8").replace("\r\n","\n")
        self.assertEqual(result.returncode, int(fail), (args,out[:600],out[-300:]))
        return out

    def write(self, name, text):
        path = self.work/name
        path.write_bytes(text.encode("utf-8"))
        return path

    def test_examples(self):
        for name in ("pixel","elapsed","wire"):
            self.cli("fmt",HERE/(name+".cw"),"--check")
        for path,size,checks,deadline,bound,expected in (
                (PIXEL,52,9,150,134,[63488,2016,0,2081,0]),
                (ELAPSED,38,8,120,106,[4,1,0,65535,0])):
            self.assertIn(f"{checks} checks",self.cli("test",path,path.with_suffix(".cwt")))
            lines = self.cli("simulate",path,HOST,path.with_suffix(".cwr")).splitlines()
            self.assertEqual([int(line.rsplit(" ",1)[-1]) for line in lines],expected)
            self.assertEqual(["Late (fallback, state reset)" in line for line in lines],
                             [False,False,True,False,False])
            summary = self.cli("check",path,HOST)
            self.assertIn(f"{size} instructions · 1280 B",summary)
            self.assertIn(f"{bound} us / {deadline} us deadline",summary)
            source,_ = review.load_source(path)
            def changed(d):
                return self.write("boundary.cw",source.decode().replace(f"{deadline}us",f"{d}us"))
            self.assertIn("0 us local slack",self.cli("check",changed(bound),HOST))
            too_short = changed(bound-1)
            self.assertIn("response exceeds deadline",self.cli("check",too_short,HOST,fail=True))
            # The functional plan makes no claim about the target.
            text = self.cli("verify",path,"--with",too_short,"--plan")
            self.assertEqual(text.count("\treuse\t1\t"),4)
            self.assertEqual(text.count("\tentry\t"),2)

    def test_independent_review(self):
        raw = self.cli(*PAIR,"--plan").encode()
        receipt = group.check([PIXEL,ELAPSED],raw)
        self.assertEqual(receipt["theorem"],"ReviewGroup.verified")
        self.assertEqual((receipt["total"],receipt["fresh"],receipt["reused"]),(10,6,4))
        for index,path in enumerate((PIXEL,ELAPSED)):
            files = receipt["documents"][index]["files"]
            self.assertEqual(files["manifest"],sha256(path.read_bytes()).hexdigest())
            self.assertEqual(files["wire.cw"],sha256((HERE/"wire.cw").read_bytes()).hexdigest())

    def test_reject_plan_fields(self):
        raw = self.cli(*PAIR,"--plan").strip()
        good = group.plan(raw.encode(),2)
        self.assertEqual(good,group.plan(raw.replace("\n","\r\n").encode()+b"\r\n",2))
        reused = "2\t0\tWire.word\t10\t0\treuse\t1\t126\t4"
        self.assertIn(reused,raw)
        for attack in [
            raw.replace(group.VERSION,"0.0.0",1), raw.replace("reuse\t2\n","fresh\t2\n"),
            raw+"\n"+reused, raw.replace(reused+"\n",""), raw+"\n#eval 1",
            raw.replace("1\t1\tWire","1\t0\tWire"), raw.replace("\tentry\t0","\tentry\t1"),
            raw.replace("Wire.word","Wire.word;"), raw.replace("Wire.word","δ"),
            raw.replace(reused,reused.replace("126","125")),
            raw.replace("reuse\t1\t","reuse\t2\t"),raw.replace("126\t4","0\t4"),
            raw.replace("126\t4","126\t3"),raw.replace("10\t0\tfresh","257\t0\tfresh"),
            raw.replace("\t38\t0\tentry","\t38\t17\tentry")]:
            self.assertNotEqual(raw,attack)
            with self.assertRaises(review.Rejected):
                group.plan(attack.encode("utf-8"),2)
        for count in (0,1,3,9):
            with self.assertRaises(review.Rejected):
                group.plan(raw.encode(),count)
        for flags in (("--fresh","--fresh"),("--lean","--plan"),("--check",),("--plan",HOST)):
            self.cli(*PAIR,*flags,fail=True)

    def test_changed_program(self):
        a = self.write("left.cw","const C = 2;\n"+SINGLE)
        b = self.write("right.cw","// different position\nconst C=2;\n"+SINGLE)
        plan = self.cli("verify",a,"--with",b,"--plan").encode()
        self.assertIn(b"\treuse\t1\t",plan)
        # Even an unused changed declaration requires a fresh proof.
        b.write_bytes(a.read_bytes().replace(b"= 2",b"= 3"))
        self.assertNotIn("\treuse\t1\t",self.cli("verify",a,"--with",b,"--plan"))
        with self.assertRaises(review.Rejected):
            group.check([a,b],plan)
        b.write_bytes(a.read_bytes())
        with self.assertRaises(review.Rejected):
            group.check([a,b],plan.replace(b"\tone\t",b"\tfake\t"))
        with self.assertRaises(review.Rejected):
            group.check([a,b],plan.replace(b"\tfresh\t0\t0\t0",b"\tentry\t0\t0\t0"))
        with self.assertRaises(review.Rejected):
            group.check([a,b],plan,["2:one=0"])

    def test_counterexamples(self):
        a = self.write("a.cw",SINGLE)
        for claim,reason in (
            ("ensures { result > 0 }","counterexample"),
            ("requires { x > 10 } requires { x < 3 }","empty precondition domain")):
            b = self.write("b.cw",SINGLE+f"fn two(x:u8)->u8 {claim} {{ return one(x); }}")
            for flags in ([],["--fresh"]):
                err = self.cli("verify",a,"--with",b,*flags,"--lean",fail=True)
                self.assertIn("document 2",err)
                self.assertIn(reason,err)
            # Being able to print a plan does not establish safety.
            raw = self.cli("verify",a,"--with",b,"--plan").encode()
            with self.assertRaises(review.Rejected):
                group.check([a,b],raw)

    def test_initialization_and_chains(self):
        a = self.write("a.cw","fn first(x:u8)->u8 requires {x>10} {return x;}")
        b = self.write("b.cw",a.read_text()+SINGLE)
        c = self.write("c.cw",b.read_text()+"fn last(x:u8)->u8 {return one(x);}")
        args = ("verify",a,"--with",b,"--with",c)
        raw = self.cli(*args,"--plan").encode()
        self.assertEqual(raw.count(b"\treuse\t2\t"),2)
        with self.assertRaises(review.Rejected):
            group.check([a,b,c],raw)
        self.assertEqual(group.check([a,b,c],raw,["1:first=11"])["reused"],3)
        fresh = self.cli(*args,"--fresh","--plan").encode()
        given = [f"{i}:first={i+10}" for i in range(1,4)]
        self.assertEqual(group.check([a,b,c],fresh,given)["fresh"],6)

    def test_meaning(self):
        generated = self.cli(*PAIR,"--lean").encode()
        self.assertEqual(generated.count(b"theorem first : seeded old Scan.program"),6)
        trusted = (HERE/"Meaning.lean.inc").read_bytes()
        p = subprocess.run(["lean","--tstack=65536","-j1","--stdin"],cwd=ROOT,
                           input=generated+b"\n"+trusted,capture_output=True,timeout=2400)
        out = p.stdout+p.stderr
        self.assertEqual(p.returncode,0,out[-2400:])
        programs.check_axioms(out,["GroupProof.Document2.LibraryProof.reused","WireMeaning.pixel",
                                   "WireMeaning.elapsed","GroupProof.Document1.ProjectProof.verified",
                                   "GroupProof.Document2.ProjectProof.verified"])

    @unittest.skipUnless(FULL,"also check generated, stale, and reordered files with --full")
    def test_script_identity(self):
        args = (*PAIR,"--check",self.work/"pair.lean")
        source = self.cli(*PAIR,"--lean")
        path = self.write("pair.lean",source)
        self.assertIn("6 fresh · 4 reused",self.cli(*args))
        self.cli("verify",ELAPSED,"--with",PIXEL,"--check",path,fail=True)
        self.cli(*PAIR,"--fresh","--check",path,fail=True)
        changed = self.work/"elapsed.cwp"
        changed.write_bytes(ELAPSED.read_bytes())
        for part in ("elapsed.cw","wire.cw"):
            (self.work/part).write_bytes((HERE/part).read_bytes())
        wire = self.work/"wire.cw"
        wire.write_bytes(wire.read_bytes()+b"\n")
        revised = ("verify",PIXEL,"--with",changed)
        self.assertEqual(self.cli(*revised,"--plan"),self.cli(*PAIR,"--plan"))
        self.cli(*revised,"--check",path,fail=True)
        path.write_bytes(source.encode()+b"\n#eval 0\n")
        self.cli(*args,fail=True)
        path.write_bytes(source.replace(group.VERSION,"0.0.0",1).encode())
        self.cli(*args,fail=True)
        self.assertIn("10 fresh · 0 reused",self.cli(*PAIR,"--fresh"))

    @unittest.skipUnless(FULL,"run separate guest certificates and reject a swapped guest with --full")
    def test_guests(self):
        files = []
        for path,size,counts in ((PIXEL,3422,(590,49,639)),(ELAPSED,2561,(379,49,428))):
            folder = self.work/path.stem
            self.assertIn("Origin.",self.cli("verify",path,HOST,"--emit",folder))
            binary = folder/"program.wasm"
            record = review.review(path,HOST,binary)
            self.assertEqual(record["theorem"],"Review.project")
            self.assertEqual(record["sizes"]["binary"],size)
            self.assertEqual(record["opcodes"],dict(zip(("begin","finish","joint"),counts,strict=True)))
            files.append(binary)
        with self.assertRaises(review.Rejected):
            review.review(PIXEL,HOST,files[1])
        self.cli("attest",ELAPSED,HOST,files[0],"--check",self.work/"pixel/Origin.lean",fail=True)


if __name__=="__main__":
    unittest.main(argv=[sys.argv[0]],verbosity=2)
