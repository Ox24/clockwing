"""Assemble the public site and a file:// compatible offline copy."""
from base64 import b64encode
import json
from pathlib import Path
import shutil

ROOT=Path(__file__).resolve().parents[1]
ASSETS=["icon.svg","swallow.png","clockwing.svg","banner.svg","banner-dark.svg"]


def assemble(dest, offline=False, preview=False):
    (dest/"brand").mkdir(parents=True,exist_ok=True)
    for name in ASSETS:
        shutil.copyfile(ROOT/"brand"/name,dest/"brand"/name)
    src=ROOT/"site"
    for name in ["index.html","lab.html","timing.js","engine.js","lab.js","inspector.js","style.css"]:
        shutil.copyfile(src/name,dest/name)
    if offline:
        data=dict(wasm=b64encode((src/"compiler.wasm").read_bytes()).decode(),
                  examples=json.loads((src/"examples.json").read_text(encoding="utf-8")))
        code=(src/"engine.js").read_text(encoding="utf-8")
        (dest/"engine.js").write_bytes(("window.clockwingOffline="+json.dumps(data)+";\n"+code).encode())
    else:
        for name in ["compiler.wasm","examples.json"]:
            shutil.copyfile(src/name,dest/name)
    if not preview:
        shutil.copyfile(ROOT/"output/pdf/clockwing.pdf",dest/"clockwing.pdf")
        shutil.copyfile(ROOT/"paper/citation.bib",dest/"citation.bib")


if __name__=="__main__":
    import sys
    for name in ["public","offline"]:
        assemble(ROOT/"dist"/name, name=="offline","--preview" in sys.argv)
