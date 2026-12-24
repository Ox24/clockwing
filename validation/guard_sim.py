"""Drive Yosys-generated CXXRTL with actual clock edges and compare every bit."""
from argparse import ArgumentParser
from hashlib import sha256
from importlib.util import find_spec
import json
import os
from pathlib import Path
import struct
import subprocess
import tempfile

from guard import ROOT, require, tool

BIN = "guard_vectors" + (".exe" if os.name == "nt" else "")
EXE = ROOT/"target/release/examples"/BIN
BYTES = 113 * 4


def check(source, profile, rtl):
    spec = find_spec("yowasp_yosys")
    require(spec, "install YoWASP Yosys to obtain its CXXRTL runtime headers")
    include = Path(spec.origin).parent/"share/include/backends/cxxrtl/runtime"
    require((include/"cxxrtl/cxxrtl.h").is_file(), "missing CXXRTL headers")
    with tempfile.TemporaryDirectory() as work:
        path = Path(work)
        (path/"gate.v").write_bytes(rtl.read_bytes())
        recipe = "read_verilog gate.v; prep -top cw_guard; check -assert; write_cxxrtl guard.cc"
        subprocess.run([tool(), "-q", "-p", recipe], cwd=work, check=True, timeout=100)
        exe=path/("compare.exe" if os.name=="nt" else "compare")
        subprocess.run([os.environ.get("CXX","g++"), "-std=c++17", "-O1", "-I", str(include), "-I", ".",
                        str(ROOT/"validation/guard_runner.cc"), "-o", str(exe)],cwd=work,check=True,timeout=120)
        vectors = path/"edges.bin"
        with vectors.open("wb") as stream:
            subprocess.run([EXE,source,profile],cwd=work,stdout=stream,check=True,timeout=60)
        checked = int(subprocess.check_output([exe,vectors],cwd=work,timeout=60))
        data = vectors.read_bytes()
        require(checked*BYTES==len(data) and checked>0, "missing or truncated edge comparison")
        publications = sum(struct.unpack_from("<I",data,k+47*4)[0] for k in range(0,len(data),BYTES))
        require(publications>=2, "no successful kernel handoff")
        print(source.stem,checked,"edges and",publications,"commits agree",flush=True)
        return dict(edges=checked,publications=publications,vectors_sha256=sha256(data).hexdigest())


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--compare",type=Path)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--timed",action="store_true")
    group.add_argument("--devices",action="store_true")
    parser.add_argument("--output",type=Path)
    args = parser.parse_args()
    subprocess.run(["cargo","build","--locked","--release","--example","guard_vectors"],
                   cwd=ROOT,check=True)
    records={}
    folders = ("timed",) if args.timed else ("examples","networks")
    for folder in (("devices",) if args.devices else folders):
        for src in sorted((ROOT/folder).glob("*.cw")):
            dist=ROOT/"dist"
            if folder != "examples":
                dist=dist/folder
                host=src.with_suffix(".host")
                if not host.is_file():
                    host=ROOT/"profiles/local.host"
            else:
                host=ROOT/"profiles"/("pac.host" if src.stem=="diverter" else "local.host")
            records[src.stem]=check(src,host,dist/src.stem/"guard.v")
    print(sum(x["edges"] for x in records.values()),"edges overall")
    if args.compare:
        require(json.loads(args.compare.read_bytes())==records,"simulation changed")
    if args.output:
        args.output.write_bytes((json.dumps(records,indent=2,sort_keys=True)+"\n").encode())


if __name__=="__main__":
    main()
