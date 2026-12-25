"""Assemble the public site and a file:// compatible offline copy."""
from base64 import b64encode
import json
from pathlib import Path
import shutil

if __package__:
    from . import build_record
    from .toolchain import embedded, portable
    from .projects import asset
    from .programs import asset as program_data
else:
    import build_record
    from toolchain import embedded, portable
    from projects import asset
    from programs import asset as program_data

ROOT=Path(__file__).resolve().parents[1]
ASSETS=["icon.svg","swallow.png","clockwing.svg","banner.svg","banner-dark.svg"]


def assemble(dest, offline=False, preview=False):
    if not preview:
        build_record.check(ROOT)
    module=portable((ROOT/"site/compiler.wasm").read_bytes(),"compiler.wasm")
    (dest/"brand").mkdir(parents=True,exist_ok=True)
    for name in ASSETS:
        shutil.copyfile(ROOT/"brand"/name,dest/"brand"/name)
    src=ROOT/"site"
    (dest/"project-data.js").write_bytes(asset())
    (dest/"program-data.js").write_bytes(program_data())
    for name in ["index.html","home.css","home.js","roadmap.html","roadmap.css","core.html","events.html","events.css","events.js","mixed.html","mixed.css","mixed.js","history.html","history.css","history.js","invariants.html","invariants.css","invariants.js","proofs.html","proofs.css","proofs.js","recovery.html","recovery.css","recovery.js","editor.html","editor.css","editor.js","syntax.js","run.js","guide.js","project.html","project.css","project.js","project-ui.js","studies.html","lab.html","evidence.js","timing.js","guard.js","engine.js","lab.js","inspector.js","meter.css","meter.js","paths.js","style.css","route.html","route.css","route.js","timer.html","timer.js","timer.css","domain.html","domain.css","register.js","domain.js"]:
        shutil.copyfile(src/name,dest/name)
    shutil.copyfile(ROOT/"dist/devices/rank/Tracking.lean",dest/"Tracking.lean")
    net=ROOT/"dist/networks"
    shutil.copyfile(net/"Route.lean",dest/"Route.lean")
    modules=[b64encode((net/node/"direct.wasm").read_bytes()).decode() for node in ("sensor","filter","fan")]
    raw=(ROOT/"networks/temperatures.trace").read_text(encoding="utf-8").splitlines()
    samples=[int(row.split()[0]) for row in raw if row.split("#")[0].strip()]
    data=dict(modules=modules, samples=samples)
    if offline:
        data["proof"]=(net/"Route.lean").read_text(encoding="utf-8")
    (dest/"route-data.js").write_bytes(("window.Cooling="+json.dumps(data)+";\n").encode())
    if offline:
        # file: origins cannot reliably download sibling files by link.
        proof=(dest/"Tracking.lean").read_text(encoding="utf-8")
        page=(src/"domain.js").read_text(encoding="utf-8")
        (dest/"domain.js").write_bytes(("window.localTracking="+json.dumps(proof)+";\n"+page).encode())
        data=dict(wasm=b64encode(module).decode(),
                  examples=json.loads((src/"examples.json").read_text(encoding="utf-8")))
        code=(src/"engine.js").read_text(encoding="utf-8")
        script=("window.clockwingOffline="+json.dumps(data)+";\n"+code).encode()
        embedded(module,script)
        (dest/"engine.js").write_bytes(script)
    else:
        (dest/"compiler.wasm").write_bytes(module)
        shutil.copyfile(src/"examples.json",dest/"examples.json")
    if not preview:
        for paper in ["clockwing-language.pdf","clockwing.pdf", "clockwing-routes.pdf", "clockwing-guard.pdf", "clockwing-timer.pdf", "clockwing-refinement.pdf","clockwing-latches.pdf"]:
            shutil.copyfile(ROOT/"output/pdf"/paper, dest/paper)
        for citation in ["language-citation.bib","citation.bib", "route-citation.bib", "guard-citation.bib", "timer-citation.bib", "refinement-citation.bib","latch-citation.bib"]:
            shutil.copyfile(ROOT/"paper"/citation, dest/citation)


if __name__=="__main__":
    import sys
    for name in ["public","offline"]:
        assemble(ROOT/"dist"/name, name=="offline","--preview" in sys.argv)
