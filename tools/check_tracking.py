"""Distinguish correct compilation from agreement with the external decoder.

Exchange two output addresses while keeping every named postcondition.
Regenerate the code *and* its proof, check both with the generic verifier,
run two jobs in V8 and require rejection by the fixed-pin specification.
Independently exchange the physical output mapping, keeping the module.
"""
import csv
import io
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_delivery import ROOT, cli, instance, lean, require
from delivery import REQUIRED, literal


RUN = """
const assert=require("node:assert/strict");
const fs=require("node:fs");
function run(path){
  const guest=new WebAssembly.Instance(new WebAssembly.Module(fs.readFileSync(path))).exports;
  return [0,1].map((d,j)=>{
    [d,1,0].forEach((value,k)=>assert.equal(guest.put(k,value),0));
    assert.equal(guest.begin(j,j,1,223,20),0);
    assert.equal(guest.finish(96),0);
    assert.deepEqual([guest.get(0),guest.get(1)],[0,1]);
    return guest.get(2)+2*guest.get(3)+4*guest.get(4);
  });
}
assert.deepEqual(run(process.argv[1]),[0,1]);
assert.deepEqual(run(process.argv[2]),[0,2]);
"""


def checked(source, binary):
    host = "devices/rank.host"
    data = cli("wasm", source, host)
    if binary.exists():
        require(binary.read_bytes() == data, "regenerate Rank")
    else:
        binary.write_bytes(data)
    proof = cli("refine", source, host, binary, "--lean")
    require(literal(proof) == data, "wrong bytes in claim")
    return instance(proof)


def rejected(script, theorem):
    start = script.index("theorem " + theorem)
    location = script.index("  rfl", start)
    faulty = script[:location] + "  rfl -- swapped pins" + script[location + 5:]
    log = lean(faulty, errors=["rfl -- swapped pins"])
    require("tactic 'rfl' failed" in log.lower() and log.count(": error:") == 1, log[-1200:])


def mapped(layout):
    args = ["domain", "devices/rank.cw", "devices/rank.host", layout]
    dev = cli(*args, "--lean").decode()
    report = cli(*args, "--audit", "devices/rank.csv").decode()
    rows = list(csv.DictReader(io.StringIO(report)))
    tags = [bytes.fromhex(r["selected_image"])[6] for r in rows[:2]]
    return dev[dev.index("namespace Device\n"):], tags


def main():
    os.chdir(ROOT)
    expected = Path("dist/devices/rank/direct.wasm")
    path = Path("devices/rank.cw")
    extra = Path("devices/Tracking.lean.inc").read_text(encoding="utf-8")
    layout = Path("devices/rank.domain")
    ports = Path("devices/Ports.lean.inc").read_text(encoding="utf-8")
    good = checked(path, expected) + "\n" + extra
    device, tags = mapped(layout)
    require(tags == [0, 1], tags)
    clean = good + "\n" + device + "\n" + ports
    require("Tracking.device" in lean(clean, keys=REQUIRED), "missing original theorem")
    with TemporaryDirectory() as work:
        source, binary = Path(work)/"swap.cw", Path(work)/"swap.wasm"
        text = path.read_text(encoding="utf-8")
        for bit in (0, 1):
            needle = f"bit{bit} : bool at {2+bit}"
            require(text.count(needle) == 1, needle)
            text = text.replace(needle, f"bit{bit} : bool at {3-bit}")
        source.write_bytes(text.encode())
        body = checked(source, binary)
        lean(body, keys=REQUIRED)
        subprocess.run(["node", "-e", RUN, expected, binary], check=True, timeout=30)
        rejected(body + "\n" + extra, "conversion : Implements Delivery.plan")

        changed = Path(work)/"swap.domain"
        lines = []
        for line in layout.read_text(encoding="utf-8").splitlines():
            if line.split()[:2] in (["write", "bit0"], ["write", "bit1"]):
                line = line[:-1] + str(1 - int(line[-1]))
            lines.append(line)
        changed.write_bytes(("\n".join(lines)+"\n").encode())
        device, tags = mapped(changed)
        require(tags == [0, 2], tags)
        require("Device.staged" in lean(good + "\n" + device, keys=REQUIRED), "mapping is invalid")
        rejected(good + "\n" + device + "\n" + ports, "contract (base")
    print("Both swaps changed the second tag from 1 to 2. Both passed generic checks. "
          "Lean rejected each fixed decoder contract.")


if __name__ == "__main__":
    main()
