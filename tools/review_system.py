"""Review a system manifest and numbered guest files with Lean alone.

Use a trusted project manifest. Paths in it locate the source and profile
files. The guest directory need contain only task-0.wasm, task-1.wasm, ...
No supplied Lean script, schedule report, compiler or SMT solver is run.
"""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import review


def kind(events, mixed):
    if events and mixed:
        raise review.Rejected("choose only one deployment mode")
    return "Mixed" if mixed else "Events" if events else "System"


def template(n, events=False, mixed=False, refute=False):
    # The only variable in the proof text is the bounded number of jobs.
    # No name, path, comment, or external proof fragment is interpolated.
    if not 1 <= n <= 8:
        raise review.Rejected("expected 1 to 8 tasks")
    if refute and not mixed:
        raise review.Rejected("witness requires mixed scheduling")
    mode = kind(events,mixed)
    group = "Clockwing"+mode
    header = "Review"+mode+".lean"
    first = (review.ROOT/"tools"/header).read_text(encoding="utf-8")
    fields = "rfl rfl rfl" if events or mixed else "rfl rfl"
    snippet = review.SCRIPT.read_text(encoding="utf-8").split("namespace Review\n",1)[1]
    core = snippet.split("end Review",1)[0]
    parts = [first]
    for i in range(n):
        parts += [f"namespace J{i}",core.replace("#clockwing_input",f"#clockwing_job {i}"),f"""
noncomputable def record := proposal {i} source profile binary image host limits
theorem ready : {group}.Ready settings.target record :=
  {group}.ready _ _ image host result.1 code config (by decide +kernel) {fields}
    (by decide +kernel) (by decide +kernel)
#print axioms ready
end J{i}
"""]
    records = ", ".join(f"J{i}.record" for i in range(n))
    parts += [f"""
noncomputable def records := [{records}]
theorem supported : ∀ task ∈ records, {group}.Ready settings.target task ∧
    ClockwingFront.FirstScan.Possible task.source task.profile task.guest := by
  intro task mem
  simp only [records,List.mem_cons,List.not_mem_nil,or_false] at mem
"""]
    for i in range(n-1):
        parts += [f"  rcases mem with eq | mem\n  · subst task\n    exact ⟨J{i}.ready,J{i}.feasible⟩"]
    parts += ["  subst task",f"  exact ⟨J{n-1}.ready,J{n-1}.feasible⟩"]
    if refute:
        parts.append("""
#clockwing_miss
theorem indexed : ClockwingMixed.Indexed records := by decide +kernel
theorem refuted : ClockwingMixed.Miss.Refuted manifest traceBytes records :=
  ClockwingMixed.Miss.refuted _ _ _ _ _ parsed (by decide +kernel) (by decide +kernel)
    (fun task mem => (supported task mem).1) indexed (by decide +kernel)
#print axioms supported
#print axioms indexed
#print axioms refuted
end ReviewMixed
""")
        return "\n".join(parts)
    if events or mixed:
        parts.append(f"""
theorem layout : {group}.Layout setup records := by decide +kernel
theorem deadlines : {group}.Verified manifest records :=
  {group}.{mode.lower()} _ _ _ _ parsed (by decide +kernel) (by decide +kernel)
    (fun task mem => (supported task mem).1) layout
#print axioms supported
#print axioms layout
#print axioms deadlines
end Review{mode}
""")
        return "\n".join(parts)
    parts += ["""
theorem layout : ClockwingLane.separated (records.map ClockwingSystem.Entry.slot) = true :=
  by decide +kernel
theorem deadlines : ClockwingSystem.Verified manifest records :=
  ClockwingSystem.system _ _ _ parsed (by decide +kernel) (by decide +kernel)
    (fun task mem => (supported task mem).1) layout
#print axioms supported
#print axioms layout
#print axioms deadlines
end ReviewSystem
"""]
    return "\n".join(parts)


def paths(text, events=False, mixed=False):
    rows=[line.split(b"#",1)[0].split() for line in text.split(b"\n")]
    kind(events,mixed)
    queued=events or mixed
    label=b'mixed' if mixed else b'fifo'
    if queued and (not rows or len(rows[0])!=2 or rows[0][0]!=label):
        raise review.Rejected('expected a mixed manifest' if mixed else 'expected a FIFO manifest')
    commands=[line for line in rows if line][4 if queued else 3:]
    if not 1 <= len(commands) <= 8:
        raise review.Rejected("expected 1 to 8 tasks")
    result=[]
    for row in commands:
        if len(row)!=3 or row[0]!=b"run":
            raise review.Rejected("expected run SOURCE HOST")
        for token,ext in zip(row[1:],(b".cw",b".host"),strict=True):
            if (not token.endswith(ext) or len(token)>255 or not re.fullmatch(rb"[A-Za-z0-9._/-]+",token)
                    or token.startswith(b"/") or b"//" in token):
                raise review.Rejected("expected a relative source or profile path")
        result.append(tuple(p.decode("ascii") for p in row[1:]))
    return result


def proof_log(text, data, events=False, mixed=False, refute=False):
    expected = "Review"+kind(events,mixed)+"."
    for prefix in ("ReviewSystem.", "ReviewEvents.", "ReviewMixed."):
        if prefix!=expected and prefix in text:
            raise review.Rejected("unexpected periodic proof" if prefix=="ReviewSystem." else "unexpected deployment proof")
    text=text.replace(expected, "ReviewSystem.")
    pending={"parsed","indexed","supported","refuted"} if refute else {"parsed","layout","supported","deadlines"}
    rows=[[] for _ in data]
    index=-1
    for line in text.splitlines():
        if not line.strip():
            continue
        if line.startswith("Read "):
            index+=1
        if line.startswith("'ReviewSystem.J"):
            if not line.startswith(f"'ReviewSystem.J{index}."):
                raise review.Rejected("missing job report")
            line=line.replace(f"ReviewSystem.J{index}.","Review.",1)
            if not line.startswith("'Review.ready'"):
                if not 0<=index<len(data):
                    raise review.Rejected("unexpected job report")
                rows[index].append(line)
                continue
            line=line.replace("Review.ready",f"ReviewSystem.job{index}",1)
        if line.startswith("'ReviewSystem."):
            m=re.fullmatch(r"'ReviewSystem\.(\w+)' (?:does not depend on any axioms|depends on axioms: \[(.*)\])",line)
            if not m or (m[2] and set(m[2].split(", ")) - review.AXIOMS):
                raise review.Rejected("invalid theorem log")
            if m[1]==f"job{index}" and 0<=index<len(data) and "ready" not in data[index]:
                data[index]["ready"]=True
            elif m[1] in pending:
                pending.remove(m[1])
            else:
                raise review.Rejected("unexpected theorem")
        elif 0<=index<len(data):
            rows[index].append(line)
        else:
            raise review.Rejected("unexpected output: "+line[:200])
    if pending or index+1!=len(data):
        raise review.Rejected("incomplete proof log")
    for record,log in zip(data,rows,strict=True):
        sizes,caps=review.evidence("\n".join(log))
        if not record.pop("ready",False) or sizes!=record["sizes"]:
            raise review.Rejected("file sizes or proof names disagree")
        record["opcodes"]=dict(zip(("begin","finish","joint"),caps,strict=True))


def check(manifest, directory, examples=None, events=False, mixed=False, witness=None):
    if witness is not None and not mixed:
        raise review.Rejected("witness requires --mixed")
    raw=review.load_file(manifest,16384)
    pairs=paths(raw,events,mixed)
    examples=examples or {}
    if set(examples)-set(range(len(pairs))):
        raise review.Rejected("unknown example index")
    env=os.environ.copy()
    records=[]
    with tempfile.TemporaryDirectory() as work:
        def save(key,b):
            dest=Path(work)/key
            dest.write_bytes(b)
            env["CW_"+key]=str(dest.resolve())
        save("SYSTEM",raw)
        if witness is not None:
            trace=review.load_file(witness,16384)
            if sum(bool(row.split(b"#",1)[0].strip()) for row in trace.split(b"\n"))>128:
                raise review.Rejected("a witness can include at most 128 releases")
            save("MISS",trace)
        # Repeated labels read the very same bytes, even if a file changes.
        frozen={}
        for i,(src,host) in enumerate(pairs):
            record={"source":src,"profile":host,"sizes":[],"sha256":{}}
            sample=examples.get(i)
            env.pop("CW_EXAMPLE_"+str(i),None)
            if sample is not None:
                if len(sample)>2048 or not re.fullmatch(r"[0-9]+(?:,-?[0-9]+)*",sample):
                    raise review.Rejected("bad initial witness")
                env["CW_EXAMPLE_"+str(i)]=sample
                record["example"]=sample
            for path,(name,cap) in zip([manifest.parent/src,manifest.parent/host,directory/f"task-{i}.wasm"],
                                      review.FILES,strict=True):
                if path not in frozen:
                    frozen[path]=review.load_file(path,cap)
                b=frozen[path]
                record["sizes"].append(len(b))
                record["sha256"][name]=sha256(b).hexdigest()
                save(name.upper()+"_"+str(i),b)
            records.append(record)
        process = review.run_lean(env, source=template(len(pairs), events, mixed, witness is not None).encode("utf-8"),
                                  timeout=1800)
    log=(process.stdout+process.stderr).decode("utf-8","replace")
    if process.returncode:
        messages=[s[:400] for s in log.splitlines() if "error:" in s]
        raise review.Rejected("\n".join(messages[:3]) if messages else log[:800])
    proof_log(log,records,events,mixed,witness is not None)
    if witness is not None:
        return {"manifest_sha256":sha256(raw).hexdigest(),"trace_sha256":sha256(trace).hexdigest(),
                "tasks":records,"theorem":"ReviewMixed.refuted"}
    theorem='Review'+kind(events,mixed)+'.deadlines'
    return {"manifest_sha256":sha256(raw).hexdigest(),"tasks":records,"theorem":theorem}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("manifest",type=Path)
    parser.add_argument("directory",type=Path)
    parser.add_argument("--example",action="append",default=[],help="index=offset,value,... for a particular task")
    mode=parser.add_mutually_exclusive_group()
    mode.add_argument("--mixed",action="store_true",help="Check periodic and sporadic jobs on one FIFO processor")
    mode.add_argument("--events",action="store_true",help="Check sporadic FIFO contracts and capacity")
    parser.add_argument("--witness",type=Path,help="Check a concrete setup-induced deadline miss with --mixed")
    parser.add_argument("--compare",type=Path)
    parser.add_argument("--output",type=Path)
    args=parser.parse_args()
    try:
        witness={}
        for item in args.example:
            parts=item.split("=",1)
            if len(parts)!=2 or not re.fullmatch("[0-7]",parts[0]) or int(parts[0]) in witness:
                raise review.Rejected("expected a single INDEX=OFFSET,VALUE,... for each task")
            witness[int(parts[0])]=parts[1]
        review.prepare()
        report=check(args.manifest,args.directory,witness,args.events,args.mixed,args.witness)
        if args.compare and json.loads(args.compare.read_bytes())!=report:
            raise review.Rejected("manifest or file digests differ from reference")
    except (review.Rejected,OSError,subprocess.TimeoutExpired) as e:
        sys.exit(f"NOT VERIFIED\n{e}")
    if args.output:
        args.output.write_bytes((json.dumps(report,indent=2,sort_keys=True)+"\n").encode())
    print(json.dumps(report,indent=2))
    if args.witness is not None:
        print("Lean checked every guest and a complete legal release prefix.")
        print("At the allowed setup duration, a deadline must be missed for any service durations.")
    elif args.mixed:
        print("Lean checked every guest and initial witness, FIFO capacity and deadlines for all legal mixed arrivals.")
        print("Exact release grids, minimum gaps, FIFO order, setup, processor service, prices and host model are assumptions.")
    elif args.events:
        print("Lean checked every guest and initial witness, FIFO capacity and every legal arrival sequence.")
        print("Gaps, setup, dispatch order, processor service, prices and host model are assumptions.")
    else:
        print("Lean checked every guest and its initial witness, all response bounds and all reservations.")
        print("The processor supply, service prices, wake-up bounds and host model are assumptions.")


if __name__=="__main__":
    main()
