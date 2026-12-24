"""The offline project editor must agree with the command-line compiler."""
from io import BytesIO
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest
from zipfile import ZipFile

from projects import read, ROOT

CLI=ROOT/"target/release"/("clockwing.exe" if os.name=="nt" else "clockwing")
JS=r"""
const {readFileSync}=require("node:fs");
const {loadEngine}=require("./site/engine.js");
const editor=require("./site/project.js"),zip=require("./site/evidence.js");
const wasm=readFileSync("site/compiler.wasm").toString("base64");
const data=JSON.parse(readFileSync(0,"utf8"));
loadEngine({wasm,examples:[]}).then(engine=>{
  const result=editor.analyze(engine,data);
  if(!result.ok){
    let rejected=false;
    try{editor.archive(engine,data,zip)}catch{rejected=true}
    if(!rejected)throw Error("exported a rejected program");
    process.stdout.write(result.report+"\n"+result.jobs.map(j=>j.text).join("\n"));
  }else{
    try{process.stdout.write(editor.archive(engine,data,zip))}
    catch(error){process.stdout.write(error.message)}
  }
});
"""


def run(data):
    return subprocess.check_output(["node","-e",JS],cwd=ROOT,input=json.dumps(data).encode(),timeout=90)


class Project(unittest.TestCase):
    def compare(self, data, n, folder=None):
        raw=run(data)
        self.assertTrue(raw.startswith(b"PK"),repr(raw[:500]))
        with ZipFile(BytesIO(raw)) as z, TemporaryDirectory() as work:
            self.assertIsNone(z.testzip())
            self.assertEqual(len(set(z.namelist())),len(z.namelist()))
            self.assertEqual(len(z.namelist()),4+n+len(data["files"]))
            self.assertEqual(z.read("systems/deployment.cws"),data["manifest"].encode())
            self.assertTrue(all(not s.startswith("/") and ".." not in s.split("/") for s in z.namelist()))
            base=Path(work)
            for name,text in data["files"].items():
                dest=name[3:] if name.startswith("../") else "systems/"+name
                self.assertEqual(z.read(dest),text.encode())
            if folder:
                dest=ROOT/"dist/systems"/folder
            else:
                z.extractall(work)
                dest=base/"native"
                subprocess.run([CLI,"system",base/"systems/deployment.cws","--emit",dest],
                               cwd=ROOT,check=True,capture_output=True,timeout=90)
            for f in ["schedule.txt","System.lean"]+[f"task-{i}.wasm" for i in range(n)]:
                self.assertEqual(z.read("generated/"+f),(dest/f).read_bytes(),f)
            return z.read("README.txt").decode()

    def test_examples(self):
        for name,count in [("strict",1),("complete",1),("control",3)]:
            with self.subTest(name=name):
                note=self.compare(read(name),count,name)
                self.assertIn("Exhaustive check passed",note)
                self.assertEqual("INCONCLUSIVE" in note,name=="control")

    def test_edit_carries_into_every_file(self):
        data=read("control")
        src="../blocks/merge.cw"
        data["files"][src]="# updated\n"+data["files"][src].replace("task Merge ","task Shared ")
        data["files"]["arbiter.host"]=data["files"]["arbiter.host"].replace("phase 40","phase 41")
        data["manifest"]=data["manifest"].replace("memory 196608","memory 200000")
        self.compare(data,3)

    def test_failure_diagnostics(self):
        self.assertIn("publication needs 8001 ns",run(read("late")).decode())
        data=read("control")
        files=data["files"]
        files["arbiter.host"]=files["arbiter.host"].replace("phase 40","phase 0")
        self.assertIn("reservation conflict",run(data).decode())
        data=read("control")
        label="../blocks/merge.cw"
        data["files"][label]=data["files"][label].replace("east = east && clear","east = east")
        self.assertIn("line 7 in Merge.line.e",run(data).decode())
        del data["files"][label]
        self.assertIn("is not in this project",run(data).decode())

    def test_reject_unsafe_names_and_nulls(self):
        for label in ["../../hidden.cw","/absolute.cw","../examples/x/../../file.cw","..\\thing.cw",
                      "a.host/../b.cw","../systems/strict.cw"]:
            with self.subTest(label=label):
                data=read("strict")
                data["files"][label]="ignore"
                self.assertRegex(run(data).decode(),"Unsupported archive path|Duplicate project path")
        data=read("strict")
        data["manifest"]+="\0injected"
        self.assertIn("Embedded zero byte",run(data).decode())


if __name__=="__main__":
    unittest.main(verbosity=2)
