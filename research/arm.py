"""Compile and execute the isolated ARM test image for each process domain.

Only the generated inputs and synthetic clocks are part of the test. The
core has no interrupt model or I/O peripherals. A dynamic instruction count
is not a cycle count, and a sampled stack pointer is not a stack proof.
"""
from argparse import ArgumentParser
import csv
from hashlib import sha256
from importlib.metadata import version
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile

import unicorn as uc
from unicorn import arm_const as arm
from elftools.elf.elffile import ELFFile

ROOT = Path(__file__).resolve().parents[1]
RESULT = ROOT / "research/results/arm.json"
TARGET = "thumbv7em-none-eabihf"
FLASH, INPUT, OUTPUT, STACK = 0x08000000, 0x20000000, 0x20001000, 0x2000C000
END = FLASH + 128*1024 - 4
F = ("Ok", "Invalid", "Sequence", "Input", "Arithmetic", "Assertion", "Clock", "Late",
     "Stale", "Precondition", "Postcondition")
S = ("Ok", "Argument", "Locked", "MissingReceipt", "UnexpectedReceipt", "WrongReceipt",
     "LateReceipt", "BadTime", "Wake", "Work", "Image", "Incoherent", "Exhausted", "Restart")


def require(ok, text):
    if not ok:
        raise RuntimeError(text)


def project_rustc():
    # A rustup directory override no longer applies inside TemporaryDirectory.
    # Resolve the selected compiler here, before changing the working directory.
    root = subprocess.check_output(["rustc", "--print", "sysroot"], cwd=ROOT, text=True).strip()
    compiler = Path(root) / "bin" / ("rustc.exe" if os.name == "nt" else "rustc")
    require(compiler.is_file(), f"missing compiler in selected Rust sysroot: {compiler}")
    return compiler


def build(src, tmp, compiler):
    shutil.copyfile(src, tmp/"unit.rs")
    for f in ("firmware.rs", "board.ld"):
        shutil.copyfile(ROOT/"hosts"/f, tmp/f)
    options = [compiler, "--edition=2021", "--target", TARGET, "-Dwarnings", "-Cpanic=abort",
               "-Coverflow-checks=yes", "-Copt-level=s", f"--remap-path-prefix={tmp}=."]
    subprocess.run(options+["--crate-type=rlib", "unit.rs"], cwd=tmp, check=True)
    subprocess.run(options+["-Clto=fat", "-Ccodegen-units=1", "-Clink-arg=-Tboard.ld", "firmware.rs",
                            "--extern", "unit=libunit.rlib", "-o", "test.elf"], cwd=tmp, check=True)
    with (tmp/"test.elf").open("rb") as f:
        elf = ELFFile(f)
        require(elf["e_machine"]=="EM_ARM" and elf.little_endian, "expected a little-endian ARM image")
        start = elf["e_entry"]
        step = elf.get_section_by_name(".symtab").get_symbol_by_name("step")[0]["st_value"] & ~1
        data = bytearray()
        sizes = {}
        for sec in elf.iter_sections():
            if not sec["sh_flags"] & 2 or not sec["sh_size"]:
                continue
            require(sec.name in {".text", ".rodata"} and sec.name not in sizes and
                    not sec["sh_flags"] & 1, "unexpected memory section")
            offset = sec["sh_addr"]-FLASH
            require(len(data)<=offset and offset+sec["sh_size"]<=END-FLASH, "test image exceeds flash")
            data.extend(bytes(offset-len(data)))
            data.extend(sec.data())
            sizes[sec.name] = sec["sh_size"]
        require(FLASH<=start<FLASH+len(data) and start&1 and FLASH<=step<FLASH+len(data), "missing entry")
        return bytes(data),start,step,sizes


def pair(n):
    v = int(n)
    return [v & 0xFFFFFFFF, v >> 32]


def encode(r):
    flags = sum(int(r[field]) << i for i,field in enumerate(
        ["link","complete","operational","synced","coherent"]))
    sources = [] if r["sources"]=="-" else r["sources"].split("|")
    require(len(sources)<=2 and len(r["domain"])<=32,"test ABI supports up to two tags and 16 bytes")
    hand = (1 << 64)-1 if r["handoff_ns"]=="-" else int(r["handoff_ns"])
    words = [*pair(r["job"]), int(r["session"]), *pair(r["rx_job"]), int(r["rx_session"]),
             *pair(r["read_ns"]), *pair(r["gate_ns"]), *pair(hand), int(r["stations"]),
             int(r["wc"]), flags, len(sources)]
    for tag in sources:
        session, job, sample, status = map(int,tag.split("/"))
        words.extend([*pair(job),session,*pair(sample),status])
    words.extend([0]*(28-len(words)))
    return struct.pack("<28I16s", *words, bytes.fromhex(r["domain"]))


class Trace:
    def __init__(self, step):
        self.step = step
        self.return_pc = None
        self.count = self.start = 0
        self.maximum = self.peak = 0
        self.rows = []

    def instruction(self, cpu, pc, _width, _data):
        used = STACK-cpu.reg_read(arm.UC_ARM_REG_SP)
        self.maximum = max(self.maximum, used)
        if pc == self.return_pc:
            self.rows.append((self.count-self.start,self.peak))
            self.return_pc = None
        if pc == self.step:
            require(self.return_pc is None, "recursive step")
            self.return_pc = cpu.reg_read(arm.UC_ARM_REG_LR) & ~1
            self.start, self.peak = self.count, 0
        if self.return_pc is not None:
            self.peak = max(used,self.peak)
        self.count += 1


def execute(program, rows):
    data,start,step,_ = program
    require(0<len(rows)<=32, "invalid batch length")
    cpu = uc.Uc(uc.UC_ARCH_ARM, uc.UC_MODE_THUMB|uc.UC_MODE_MCLASS)
    cpu.ctl_set_cpu_model(arm.UC_CPU_ARM_CORTEX_M4)
    cpu.mem_map(FLASH,128*1024,uc.UC_PROT_READ|uc.UC_PROT_EXEC)
    cpu.mem_write(FLASH,data)
    cpu.mem_map(INPUT,4096,uc.UC_PROT_READ)
    cpu.mem_write(INPUT,b"".join(encode(r) for r in rows))
    for page in [OUTPUT,STACK-4096]:
        cpu.mem_map(page,4096,uc.UC_PROT_READ|uc.UC_PROT_WRITE)
        cpu.mem_write(page,b"\xa5"*4096)
    for reg,value in [(arm.UC_ARM_REG_SP,STACK),(arm.UC_ARM_REG_LR,END|1),
                      (arm.UC_ARM_REG_R0,INPUT),(arm.UC_ARM_REG_R1,OUTPUT),
                      (arm.UC_ARM_REG_R2,len(rows))]:
        cpu.reg_write(reg,value)
    trace = Trace(step)
    cpu.hook_add(uc.UC_HOOK_CODE,trace.instruction)
    cpu.emu_start(start,END,count=1200000)
    require(cpu.reg_read(arm.UC_ARM_REG_PC)==END and cpu.reg_read(arm.UC_ARM_REG_R0)==0,
            "firmware did not return success within the instruction limit")
    require(cpu.reg_read(arm.UC_ARM_REG_SP)==STACK and 0<trace.maximum<=4096 and
            len(trace.rows)==len(rows), "bad stack or unexpected number of steps")
    out = cpu.mem_read(OUTPUT,4096)
    require(out[len(rows)*48:]==b"\xa5"*(4096-len(rows)*48), "unused output space was written")
    return [struct.unpack_from("<12I",out,48*i) for i in range(len(rows))],trace


def read(path):
    with path.open(newline="", encoding="utf-8") as f:
        return list(csv.DictReader(f))


def compare(program, root, name, case):
    inputs=read(ROOT/"devices"/(case+".csv"))
    expected=read(root/name/("trace.csv" if name==case else "faults.csv"))
    values,trace=execute(program,inputs)
    summary=[]
    for r,e,v,(steps,peak) in zip(inputs,expected,values,trace.rows,strict=True):
        job=int(r["job"])
        err=f"{case} job {job} disagrees"
        require(e["job"]==r["job"] and e["session"]==r["session"],err)
        if e["offer"]=="Stop":
            require(v[0]==S.index(e["detail"]) and not any(v[1:10]),err)
        else:
            require(v[0]==0 and v[1]==F.index(e["offer"]) and v[3]==S.index(e["handoff"]),err)
            require(struct.pack("<4I",*v[4:8])==bytes.fromhex(e["shadow"]).ljust(16,b"\0"),err)
            require(v[8]+(v[9]<<32)==int(r["gate_ns"])+10000,err)
            if e["offer"]=="Invalid":
                age=0xFFFFFFFF
            elif name in ("diverter","rank"):
                age=(int(r["read_ns"])-job*1000000+55000+999)//1000
            else:
                age=0
            require(v[2]==age,err)
        require(v[11]==1280 and v[10]>=v[11],err)
        summary.append(dict(job=job,offer=e["offer"],detail=e["detail"],instructions=steps,
                            scan_peak_bytes=peak))
    require(len(set(v[10] for v in values))==1, "context size changed")
    print(case, len(values), "rows agree, peak",trace.maximum, "max per step",
          max(t for t,_ in trace.rows), flush=True)
    return dict(batch_peak_bytes=trace.maximum,scan_peak_bytes=max(p for _,p in trace.rows),
                batch_instructions=trace.count,controller_bytes=values[0][10],vm_bytes=values[0][11],
                rows=summary)


def study(kit):
    root=ROOT/("devices/generated" if kit else "dist/devices")
    report=dict(unicorn=version("unicorn"),pyelftools=version("pyelftools"),target=TARGET,
                cpu="Cortex-M4",optimizer="s, fat LTO",stack_page_bytes=4096,programs={})
    compiler = project_rustc()
    with tempfile.TemporaryDirectory() as work:
        for name,cases in [("diverter",["diverter","loss"]),("limit",["limit"]),("settle",["settle","ticks"]),
                           ("rank",["rank"])]:
            p=build(root/name/"controller.rs",Path(work),compiler)
            runs={case:compare(p,root,name,case) for case in cases}
            report["programs"][name]=dict(load_bytes=len(p[0]),load_sha256=sha256(p[0]).hexdigest(),
                                          section_bytes=p[3],runs=runs)
    return report


if __name__=="__main__":
    parser=ArgumentParser()
    parser.add_argument("--kit",action="store_true")
    parser.add_argument("--check",action="store_true")
    args=parser.parse_args()
    report=study(args.kit)
    data=(json.dumps(report,indent=2,sort_keys=True)+"\n").encode()
    if args.check:
        require(data==RESULT.read_bytes(),"ARM image or observations differ from the archive")
    else:
        RESULT.write_bytes(data)
