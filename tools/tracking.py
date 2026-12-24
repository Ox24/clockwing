"""Link the finite-label theorem to a concrete, independently checked Wasm file.

This script only runs a regeneration assembled from the local proof library
and a fresh compiler invocation. A supplied artifact is compared as bytes.
"""
from argparse import ArgumentParser
from pathlib import Path
import os
import subprocess
import sys

ROOT=Path(__file__).resolve().parents[1]
PIECES=("proofs/Labels.lean","proofs/Observation.lean","proofs/Clockwing/Rank.lean",
        "devices/Tracking.lean.inc","devices/Ports.lean.inc")


def device_proof(cli):
    params=["devices/rank.cw","devices/rank.host","devices/rank.domain"]
    return subprocess.check_output([cli,"domain",*params,"--lean"]).replace(b"\r\n",b"\n")


def assemble(delivery, device):
    # The device and the guest must refer to the same instruction list,
    # object words and source clocks. Share one Instance in the proof.
    first,last=b"namespace Instance\n",b"end Instance"
    if device.count(first)!=1 or device.count(last)!=1:
        raise ValueError("ambiguous device instance")
    instance=device[device.index(first):device.index(last)+len(last)]
    if delivery.count(instance)!=1:
        raise ValueError("different controller and device instances")
    pieces=[delivery.rstrip(),device[device.index(b"namespace ClockwingLatch\n"):].strip()]
    for path in PIECES:
        body=(ROOT/path).read_bytes().splitlines()
        body=[s for s in body if not s.startswith(b"import ")]
        pieces.append(b"\n".join(body).strip())
    return b"\n\n".join(pieces)+b"\n"


def main():
    parser=ArgumentParser()
    parser.add_argument("--kit",action="store_true",help="verify the unpacked CLI kit")
    parser.add_argument("--file",type=Path,help="compare an additional downloaded certificate")
    args=parser.parse_args()
    file=args.file.resolve() if args.file else None
    os.chdir(ROOT)
    base=ROOT/("devices/generated" if args.kit else "dist/devices")/"rank"
    cli=(ROOT if args.kit else ROOT/"target/release")/("clockwing.exe" if os.name=="nt" else "clockwing")
    direct=base/"direct.wasm"
    params=["devices/rank.cw","devices/rank.host"]
    if direct.read_bytes()!=subprocess.check_output([cli,"wasm",*params]):
        sys.exit("Different diagnostic module")
    source=subprocess.check_output([cli,"refine",*params,direct,"--lean"]).replace(b"\r\n",b"\n")
    device=device_proof(cli)
    if device!=(base/"Device.lean").read_bytes():
        sys.exit("Different device certificate")
    expected=assemble(source,device)
    if source!=(base/"Delivery.lean").read_bytes() or expected!=(base/"Tracking.lean").read_bytes():
        sys.exit("Different local certificate")
    if file and file.read_bytes()!=expected:
        sys.exit("Different downloaded certificate")
    from delivery import check_batch
    check_batch([("rank",expected,direct.read_bytes())])
    print("Rank sensor sequence, fallback, fixed physical bits and exact maximal latch histories checked")


if __name__=="__main__":
    main()
