"""Build the four driver adapters and check a C host against their public ABI.

When --ecrt points at the upstream directory this also compiles a dry run
using the real EtherLab structures. No bus, network or library is opened.
"""
from argparse import ArgumentParser
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
SUFFIX = ".exe" if os.name == "nt" else ""
PROGRAMS = ("diverter", "limit", "settle", "rank")
FAULTS = {"diverter": "loss", "settle": "ticks"}
ECRT = "d9b81cfc706a8958ffb9d7018f4a819b2bfebdd17fb000918c62ad63c4cf45cd"


def call(args, code=0):
    p = subprocess.run(list(map(str, args)), capture_output=True)
    if p.returncode != code:
        raise RuntimeError(f"{args} returned {p.returncode}\n{(p.stdout+p.stderr).decode(errors='replace')}")
    return p.stdout.replace(b"\r\n", b"\n"), p.stderr.replace(b"\r\n", b"\n")


def generate(cli, out, name, verify, arm, check_only=False):
    base = out / name if check_only else out / "devices" / name
    if not check_only:
        base.mkdir(parents=True, exist_ok=True)
    code = Path("timed" if name == "settle" else "examples") / (name + ".cw")
    profile = Path("profiles") / ("pac.host" if name == "diverter" else "local.host")
    if name == "rank":
        code = Path("devices/rank.cw")
        profile = Path("devices/rank.host")
    layout = Path("devices") / (name + ".domain")
    csv = layout.with_suffix(".csv")
    cmd = [cli, "domain", code, profile, layout]
    values = {"layout": layout.read_text(encoding="utf-8"), "records": csv.read_text(encoding="utf-8")}
    files = [("layout.txt", []), ("controller.rs", ["--rust"]),
             ("Device.lean", ["--lean"]), ("trace.csv", ["--audit", csv])]
    if name in FAULTS:
        bad = Path("devices") / (FAULTS[name] + ".csv")
        values["faults"] = bad.read_text(encoding="utf-8")
        files.append(("faults.csv", ["--replay", bad]))
        failure = call(cmd + ["--audit", bad], 1)[1]
        if b"failed the observation audit" not in failure:
            raise RuntimeError(failure)
    for file, params in files:
        data, _ = call(cmd + params)
        path = base / file
        if check_only:
            if path.read_bytes() != data:
                raise RuntimeError(f"kit differs in {path}")
        else:
            path.write_bytes(data)
    if verify:
        log, _ = call(cmd + ["--verify"])
        if any(s in log for s in (b"sorry", b"warning:", b"error:")) or b"Device.lost" not in log:
            raise RuntimeError(log)
        if name == "settle" and b"Device.response0" not in log:
            raise RuntimeError("timer monitor certificate missing")
    if arm and not check_only:
        call(["rustc", "--edition=2021", "-Cpanic=abort", "-Coverflow-checks=yes", "-O", "-Dwarnings",
              "--crate-name=unit", "--crate-type=rlib", "--target=thumbv7em-none-eabihf",
              base / "controller.rs", "-o", base / "libunit-arm.rlib"])
    return values


def library(base, tmp, name):
    """Build the platform library beside the test driver, outside the kit."""
    if os.name == "nt":
        extension = ".dll"
    elif os.uname().sysname == "Darwin":
        extension = ".dylib"
    else:
        extension = ".so"
    lib = tmp / f"libcw_{name}{extension}"
    unit = tmp / f"libunit_{name}.rlib"
    rust = ["rustc", "--edition=2021", "-O", "-Dwarnings", "-Cpanic=abort", "-Coverflow-checks=yes"]
    call(rust + ["--crate-name=unit", "--crate-type=rlib", base / name / "controller.rs", "-o", unit])
    call(rust + ["--crate-name=clockwing_host", "--crate-type=cdylib", "-Clto=yes",
                 "--extern", f"unit={unit}", "hosts/bridge.rs", "-o", lib])
    return lib


def compile_host(lib, tmp, include):
    exe = tmp / (("igh" if include else "sample") + SUFFIX)
    cc = [os.getenv("CC", "gcc"), "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-pedantic"]
    if include:
        if sha256((include/"ecrt.h").read_bytes()).hexdigest() != ECRT:
            raise ValueError("use unmodified ecrt.h from the pinned 1.7.0 release")
        cc += ["-DCW_IGH", "-I", include]
        if os.name == "nt":
            # The public Linux header also declares IPv4 settings. Supply
            # the platform's struct in_addr. We never use those functions.
            prefix = tmp / "compat"
            (prefix / "netinet").mkdir(parents=True, exist_ok=True)
            (prefix / "netinet/in.h").write_bytes(b"#include <winsock2.h>\n")
            cc += ["-I", prefix]
    call(cc + ["hosts/example.c", lib, "-o", exe])
    data, _ = call([exe])
    if len(data.splitlines()) != 12 or b"10,0,0,85,10254000" not in data:
        raise RuntimeError(data)
    return data


def main():
    parser = ArgumentParser()
    parser.add_argument("--kit", action="store_true", help="check the files inside an extracted release")
    parser.add_argument("--ecrt", type=Path, help="directory containing the pinned IgH header")
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--arm", action="store_true")
    args = parser.parse_args()
    inc = args.ecrt.resolve() if args.ecrt else None
    os.chdir(ROOT)
    base = ROOT / ("devices/generated" if args.kit else "dist/devices")
    cli = (ROOT if args.kit else ROOT / "target/release") / ("clockwing" + SUFFIX)
    for name in PROGRAMS:
        generate(cli, base if args.kit else base.parent, name, args.verify, args.arm, args.kit)
    with tempfile.TemporaryDirectory() as work:
        tmp = Path(work)
        lib = library(base,tmp,"diverter")
        raw = compile_host(lib,tmp,None)
        print(raw.decode(), end="")
        if inc:
            if compile_host(lib,tmp,inc) != raw:
                raise RuntimeError("different results with the EtherLab adapter")
            print("EtherLab 1.7.0 types matched all ten state and process-image cases.")


if __name__ == "__main__":
    main()
