"""Round-trip the browser's verification archive with a separate ZIP reader."""
from io import BytesIO
from pathlib import Path
import os
import subprocess
from tempfile import TemporaryDirectory
import unittest
from zipfile import ZipFile

ROOT=Path(__file__).resolve().parents[1]
CLI=ROOT/"target/release"/("clockwing.exe" if os.name=="nt" else "clockwing")
JS=r"""
const {readFileSync}=require("node:fs");
const {loadEngine}=require("./site/engine.js");
const {bundle}=require("./site/evidence.js");
const wasm=readFileSync("site/compiler.wasm").toString("base64");
const [src,host]=readFileSync(0,"utf8").split("\0");
loadEngine({wasm,examples:[]}).then(({evaluate})=>{
  process.stdout.write(bundle(evaluate,src,host));
}).catch(e=>{console.error(e.message);process.exitCode=1;});
"""


def run(args, data=None, success=True):
    p=subprocess.run(args,cwd=ROOT,input=data,capture_output=True,timeout=420)
    if (p.returncode==0)!=success:
        raise AssertionError((p.stdout+p.stderr).decode("utf-8","replace")[-1400:])
    return p.stdout if success else p.stderr


class Editor(unittest.TestCase):
    def test_exact_editor_data(self):
        # The last newline, empty lines and spaces are not normalized by the exporter.
        source=(ROOT/"blocks/merge.cw").read_bytes().rstrip()+b"\n\n# Review note  "
        host=(ROOT/"profiles/local.host").read_bytes().rstrip()+b"\n\n"
        raw=run(["node","-e",JS],source+b"\0"+host)
        self.assertEqual(raw,run(["node","-e",JS],source+b"\0"+host))
        with TemporaryDirectory() as name, ZipFile(BytesIO(raw)) as z:
            folder=Path(name)
            self.assertIsNone(z.testzip())
            self.assertEqual(sorted(z.namelist()),sorted(["program.cw","target.host","direct.wasm",
                              "Origin.lean","Expansion.lean","bounds.txt","listing.txt","README.txt"]))
            for filename in z.namelist():
                (folder/filename).write_bytes(z.read(filename))
            task,profile,file=(folder/f for f in ("program.cw","target.host","direct.wasm"))
            self.assertEqual(task.read_bytes(),source)
            self.assertEqual(profile.read_bytes(),host)
            self.assertEqual(file.read_bytes(),(ROOT/"dist/blocks/merge/direct.wasm").read_bytes())
            for cmd,proof,tail in [("attest","Origin.lean",[file]),("expand","Expansion.lean",[])]:
                args=[CLI,cmd,task,profile,*tail]
                self.assertEqual(run([*args,"--lean"]),z.read(proof))
            # Compare before invoking Lean. A semantically inert edit also changes the claim.
            task.write_bytes(source+b"\n")
            self.assertIn(b"differs",run([CLI,"attest",task,profile,file,
                "--check",folder/"Origin.lean"],success=False))
            task.write_bytes(source)
            self.assertIn(b"Origin.from_source",run([CLI,"attest",task,profile,file,
                "--check",folder/"Origin.lean"]))

    def test_rejected_program_has_no_bundle(self):
        source=(ROOT/"examples/thermal.cw").read_bytes().replace(b"deadline 200",b"deadline 57")
        profile=(ROOT/"profiles/local.host").read_bytes()
        self.assertIn(b"deadline",run(["node","-e",JS],source+b"\0"+profile,False))


if __name__=="__main__":
    unittest.main(verbosity=2)
