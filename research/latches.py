"""Check a physical event model, a C ABI and all 12-write loss patterns.

The clocks and traffic are constructed. No fieldbus or controller is
opened. Every pattern starts with an inhibiting command that arrives.
"""
from argparse import ArgumentParser
from collections import Counter
import csv
from hashlib import sha256
import io
from itertools import product
import json
import os
from pathlib import Path
import sys
import tempfile

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/"tools"))
from devices import call, library, SUFFIX

RESULT=ROOT/"research/results/latches.json"


def require(x,msg):
    if not x:
        raise RuntimeError(msg)


def host(base,tmp):
    results={}
    for source,file in [("limit","words"),("settle","ticks")]:
        lib=library(base,tmp,source)
        exe=tmp/(file+SUFFIX)
        call([os.getenv("CC","gcc"),"-O2","-std=c11","-Wall","-Wextra","-pedantic","-Werror",
              f"hosts/{file}.c",lib,"-o",exe])
        results[file]=list(map(int,call([exe])[0].decode().strip().split(",")))
    scans,early,late=results["ticks"]
    words,clamped=results["words"]
    # Independent integer timestamp model. Every nonzero offset in this
    # square belongs to the same rounded microsecond.
    pairs=sum(1 for first in range(1,1001) for third in range(1,1001)
              if 2_000_000+third-first<2_000_000)
    beyond=sum(3_010_000+106_000-first>3_115_000 for first in range(1,1001))
    require((scans,early,late)==(4_000_000+5000,pairs,beyond),"C timer disagreement")
    require((words,clamped)==(65536,65536-301),"C word disagreement")
    print(scans,"C timer scans,",early,"early,",late,"late,",words,"word checks",flush=True)
    return dict(scans=scans,threshold_pairs=1000000,early=early,within_runs=1000,
                late=late,words=words,clamped=clamped)


def offsets():
    """Enumerate observations from both endpoints. No analytic phase
    equation, division or optimizer from the compiler enters this oracle."""
    hist=[]
    digest=sha256()
    for u in range(21):
        feasible=admitted=fixed=0
        for latest in range(32,131):
            allowed=[]
            for x in range(1000):
                # Write 0 must settle before latch 0. Write 1 must
                # arrive strictly after latch 0 and its hold interval.
                earliest_latch,latest_latch=x-u,x+u
                if 254+latest+12>earliest_latch:continue
                if 1000+180+32<=latest_latch+4:continue
                if latest_latch-180>220:continue
                if latest_latch-(-55)>420:continue
                allowed.append(x)
            require(not allowed or allowed==list(range(allowed[0],allowed[-1]+1)), "non-interval")
            digest.update(f"{u},{latest},{','.join(map(str,allowed))}\n".encode())
            admitted+=len(allowed)
            feasible+=bool(allowed)
            fixed+=360 in allowed
        hist.append(dict(uncertainty=u,points=admitted,feasible=feasible,fixed=fixed))
    return dict(configurations=21*99,points=21*99*1000,
                feasible=sum(row["feasible"] for row in hist),
                fixed=sum(row["fixed"] for row in hist),
                admitted=sum(row["points"] for row in hist),
                calendar_sha256=digest.hexdigest(),histogram=hist)


def losses(cli, tmp):
    motif="111100111100"
    total=1<<len(motif)
    stats=dict(writes=0,delivered=0,held=0,same=0,open_instead=0,closed_instead=0,
               longest=0,maximum_us=0,all_inhibiting=0,hidden_patterns=0,
               marker_mismatch=0,isolated_aliases=0,marked_hidden=0,
               max_hidden_age_us=0)
    by_gap=[0]*(len(motif)+1)
    digest=sha256()
    header=(ROOT/"devices/diverter.csv").read_text().splitlines()[0]
    chunk=512
    log=tmp/"writes.csv"
    command=[cli,"domain","examples/diverter.cw","profiles/pac.host","devices/diverter.domain"]
    for start in range(0,total,chunk):
        lines=[header]
        truth=[]
        for mask in range(start,start+chunk):
            last=None
            previous=False
            for k,signal in enumerate("0"+motif):
                job=mask*13+k+1
                base=job*1000000
                present=signal=="1"
                active=present and previous
                previous=present
                put=k==0 or not mask&(1<<(k-1))
                if put:
                    last=(job,active)
                stamp=base+340000 if put else "-"
                image="0800010000810000" if present else "0000010000810000"
                labels=f"7/{job}/{base}/1|7/{job}/{base-40000}/1"
                lines.append(f"7,{job},7,{job},{base+200000},{base+244000},{base+254000},"
                             f"{stamp},{base+365000},3,6,1,1,1,1,1,{image},{labels}")
                truth.append((mask,k,job,active,*last))
        log.write_bytes(("\n".join(lines)+"\n").encode())
        output=call(command+["--replay",log])[0]
        audit=call(command+["--audit",log],1)[1]
        require(audit.startswith(output) and b"failed the observation audit" in audit, "audit mismatch")
        rows=csv.DictReader(io.StringIO(output.decode()))
        for r,(mask,k,j,want,seen,open_bit) in zip(rows,truth,strict=True):
            held=j-seen
            age=420+held*1000
            status="Ok" if held==0 else "Lost|Held|Age|Deadline"
            match=held%2==0
            status+=("" if match else "|Marker")
            require(r["marker"]==("Match" if match else "Mismatch"),"wrong marker verdict")
            require(bytes.fromhex(r["selected_image"])[6]==seen%2,"marker did not track recorded job")
            fields=(int(r["job"]),int(r["selected_job"]),r["offer"],r["selected_status"],
                    int(r["age_upper_ns"]),r["issues"])
            require(fields==(j,seen,"Ok","Ok",age*1000,status),str(fields))
            issued=bytes.fromhex(r["shadow"])[5]
            used=bytes.fromhex(r["selected_image"])[5]
            require((issued,used)==(0x85 if want else 0x89,0x85 if open_bit else 0x89), "wrong register")
            if k==0:
                visible_difference=False
                any_open=False
                marker_alert=False
                oldest=0
                continue
            digest.update(bytes([k,held,issued,used]))
            stats["writes"]+=1
            by_gap[held]+=1
            stats["longest"]=max(stats["longest"],held)
            stats["maximum_us"]=max(stats["maximum_us"],age)
            if held:
                stats["held"]+=1
                if issued==used:stats["same"]+=1
                elif open_bit:stats["open_instead"]+=1
                else:stats["closed_instead"]+=1
            else:
                stats["delivered"]+=1
            if not match:
                stats["marker_mismatch"]+=1
                marker_alert=True
            if held and match and issued==used:
                stats["isolated_aliases"]+=1
            oldest=max(oldest,age)
            visible_difference|=want!=open_bit
            any_open|=open_bit
            if k==12:
                stats["hidden_patterns"]+=bool(mask and not visible_difference)
                stats["all_inhibiting"]+=not any_open
                stats["marked_hidden"]+=bool(mask and not marker_alert and not visible_difference)
                if mask and not visible_difference:
                    stats["max_hidden_age_us"]=max(stats["max_hidden_age_us"],oldest)
                require(marker_alert==bool(mask),"missing an entire loss pattern")
                require(visible_difference==bool(mask&0b10010010010),"command changes should be decisive")
    require(stats["writes"]==total*12 and stats["held"]==total*6,"wrong census")
    require(stats["same"]+stats["open_instead"]+stats["closed_instead"]==stats["held"],"not exhaustive")
    print(stats,flush=True)
    return dict(patterns=total,initial=total,motif=motif,age_gap_histogram=by_gap,
                digest=digest.hexdigest(),**stats)


def identifiers(cli, tmp):
    """Tag an actual two-command stream. Reconstruct each selected pair.
    We insert an extra invalid input ahead of each block to reset both
    counters. The first valid frame is a known delivered initial value.
    Neither reset nor initialization is part of the 12 tested writes.
    """
    command=[cli,"domain","devices/rank.cw","devices/rank.host","devices/rank.domain"]
    require(b"98 reachable states" in call([cli,"prove","devices/rank.cw"])[0], "rank state count")
    stock="profiles/pac.host"
    require(b"172 us / 180 us" in call([cli,"check","devices/rank.cw",stock])[0], "unexpected CPU bound")
    rejects=call([*command[:3],stock,command[4]],1)[1]
    require(b"setup misses by 95 us" in rejects, "unexpected combined admission")
    signals="0111100111100"
    requested=[int(i>0 and s+signals[i-1]=="11") for i,s in enumerate(signals)]
    rank=[requested[:i].count(x) for i,x in enumerate(requested)]
    pairs=list(zip(requested,rank))
    require(len(pairs)==len(set(pairs)) and max(rank)==6, "unexpected command pattern")
    fields={
        "commands":[0]*13,
        "parity":[i%2 for i in range(13)],
        "slot_mod_4":[i%4 for i in range(13)],
        "slot_mod_7":[i%7 for i in range(13)],
        "slot_mod_8":[i%8 for i in range(13)],
        "slot_mod_16":list(range(13)),
        "rank_mod_4":[i%4 for i in rank],
        "rank_mod_7":rank,
        "rank_mod_8":rank,
    }
    groups={key:Counter() for key in fields}
    sums=sha256()
    file=tmp/"identified.csv"
    header=(ROOT/"devices/rank.csv").read_text().splitlines()[0]
    chunk=512
    for start in range(0,4096,chunk):
        lines=[header]
        for mask in range(start,start+chunk):
            for i,s in enumerate("0"+signals,-1):
                job=mask*14+2+i
                t=job*1000000
                arrival=t+340000 if i<=0 or not mask&(1<<(i-1)) else "-"
                image="0800010000810000" if s=="1" else "0000010000810000"
                wc=5 if i==-1 else 6
                lines.append(f"7,{job},7,{job},{t+168000},{t+244000},{t+254000},{arrival},"
                             f"{t+365000},3,{wc},1,1,1,1,1,{image},7/{job}/{t}/1|7/{job}/{t-40000}/1")
        file.write_bytes(("\n".join(lines)+"\n").encode())
        rows=csv.DictReader(io.StringIO(call(command+["--replay",file])[0].decode()))
        for mask in range(start,start+chunk):
            reset=next(rows)
            require(reset["offer"]=="Invalid" and reset["selection"]=="Current" and
                    reset["detail"]=="WorkingCounter" and bytes.fromhex(reset["shadow"])[5:7]==b"\x89\x07",
                    "missing reset")
            positions=[]
            previous=0
            decoded=0
            for i,pair in enumerate(pairs):
                r=next(rows)
                if i==0 or not mask&(1<<(i-1)):
                    previous=i
                positions.append(previous)
                require(r["offer"]=="Ok" and int(r["selected_job"])==mask*14+2+previous and
                        int(r["age_upper_ns"])==420000+(i-previous)*1000000, "selection mismatch")
                expected=bytes([0x85 if pair[0] else 0x89,pair[1]])
                issued=bytes.fromhex(r["shadow"])[5:7]
                actual=bytes.fromhex(r["selected_image"])[5:7]
                require(issued==expected and actual[0] in [0x85,0x89], "wrong command")
                # Decode using only the two observed fields and known
                # command list. Never use selected_job or the loss flags.
                index=pairs.index((int(actual[0]==0x85),actual[1]))
                if index!=i:
                    decoded|=1<<(i-1)
                require(previous==index, "symbol did not identify origin")
                sums.update(issued+actual)
            require(decoded==mask, "failed to reconstruct losses")
            for key,tag in fields.items():
                groups[key][bytes(16*requested[i]+tag[i] for i in positions)] += 1
        require(next(rows,None) is None,"excess observations")
    summary={}
    for key,counts in groups.items():
        symbols=bytes(16*requested[i]+fields[key][i] for i in range(13))
        summary[key]=dict(observations=len(counts),perfect=counts[symbols],
                          histogram=dict(sorted(Counter(counts.values()).items())))
        require((len(set(symbols))==13)==(len(counts)==4096), "injectivity disagreement")
    print("observed histories",{k:v["observations"] for k,v in summary.items()},flush=True)
    return dict(recovered=4096,submitted=4096*12,stream_sha256=sums.hexdigest(),
                commands="".join(map(str,requested)),tags=rank,groups=summary)


def history_count(symbols):
    """Count distinct register histories by their last symbol. Every
    prefix can append the issued value. Retention gives one more option
    exactly when the last symbol differs. Prefixes cannot coalesce.
    """
    total=1
    ending={symbols[0]:1}
    for x in symbols[1:]:
        before=total
        total=2*before-ending.get(x,0)
        ending[x]=before
    return total


def arbitrary_labels():
    """Compare with every fixed labelling on three finite grids. By
    symmetry the known initial symbol has command 0 and label 0.
    Materialize every retained prefix, including duplicates. Collapse
    them only at the end. No call to the counting recurrence here.
    """
    runs = []
    for alphabet, q, n in [(2, 2, 7), (2, 3, 5), (3, 3, 4)]:
        total = winners = strict = 0
        for word in product(range(alphabet), repeat=n):
            seq = (0,) + word
            greedy = tuple(seq[:i].count(seq[i]) % q for i in range(1, n+1))
            candidates = {}
            for tags in product(range(q), repeat=n):
                histories = [(0,)]
                for x, label in zip(word, tags, strict=True):
                    issued = q*x + label
                    histories = [p + (v,) for p in histories for v in (p[-1], issued)]
                require(len(histories) == 1 << n, "missing loss mask")
                candidates[tags] = len(set(histories))
            peak = max(candidates.values())
            require(candidates[greedy] == peak, "suboptimal label")
            total += len(candidates)
            winners += sum(x == peak for x in candidates.values())
            strict += peak > candidates[tuple(i % q for i in range(1, n+1))]
        runs.append(dict(alphabet=alphabet, labels=q, writes=n, sequences=alphabet**n,
                         candidates=total, winners=winners, beats_slot=strict, paths=total*(1<<n)))
    return runs


def all_inputs():
    """A full twelve-sample input space with a known initial zero.
    One row per signal, preserving multiplicity of identical commands.
    A separate JS test enumerates every loss mask for every row.
    """
    digest=sha256()
    distinct=set()
    bins=Counter()
    design={name:Counter() for name in ("command","parity","slot8","rank7","rank8","slot7","rank2","slot4","rank4")}
    comparisons=Counter()
    for signal in range(4096):
        detected=[0]+[(signal>>i)&1 for i in range(12)]
        command=[0]+[a*b for a,b in zip(detected,detected[1:])]
        rank=[command[:i].count(x) for i,x in enumerate(command)]
        distinct.add(tuple(command))
        bins[max(rank)+1]+=1
        counts=[]
        for opt,tag in zip(design,([0]*13,[i%2 for i in range(13)],[i%8 for i in range(13)],
                                    [i%7 for i in rank],[i%8 for i in rank],[i%7 for i in range(13)],
                                    [i%2 for i in rank],[i%4 for i in range(13)],[i%4 for i in rank]),strict=True):
            symbols=[x*8+t for x,t in zip(command,tag,strict=True)]
            n=history_count(symbols)
            require((n==4096)==(len(set(symbols))==13),"wrong decoding horizon")
            design[opt][n]+=1
            counts.append(n)
        digest.update((",".join(map(str,counts))+"\n").encode())
        for alt,greedy in ((1,6),(7,8),(5,3),(2,4)):
            require(counts[alt]<=counts[greedy], "cyclic labels beat per-command reuse")
        a,b=counts[2:4]
        comparisons["rank7_more" if b>a else "equal" if b==a else "slot8_more"]+=1
    summary={name:dict(complete=v[4096],minimum=min(v),maximum=max(v),
                       histories=sum(n*amount for n,amount in v.items())) for name,v in design.items()}
    require(sum(bins.values())==4096 and bins[7]==summary["rank7"]["complete"],"seven-tag count")
    print("input sweep",summary,"comparison",comparisons,flush=True)
    return dict(inputs=4096,signal_mask_pairs=4096**2,commands=len(distinct),
                alphabet=dict(sorted(bins.items())),encodings=summary,
                compared=dict(comparisons),digest=digest.hexdigest())


def study(kit):
    os.chdir(ROOT)
    base=ROOT/("devices/generated" if kit else "dist/devices")
    cli=(ROOT if kit else ROOT/"target/release")/("clockwing"+SUFFIX)
    with tempfile.TemporaryDirectory() as work:
        result=dict(phases=offsets(),inputs=all_inputs(),finite=arbitrary_labels(),
                    register=losses(cli,Path(work)),
                    rank=identifiers(cli,Path(work)),host=host(base,Path(work)))
    print("offsets",result["phases"]["admitted"],result["phases"]["feasible"],result["phases"]["fixed"])
    return result


if __name__=="__main__":
    parser=ArgumentParser()
    parser.add_argument("--kit",action="store_true")
    parser.add_argument("--check",action="store_true")
    args=parser.parse_args()
    data=(json.dumps(study(args.kit),indent=2,sort_keys=True)+"\n").encode()
    if args.check:
        require(RESULT.read_bytes()==data,"latch census differs from the archive")
    else:
        RESULT.write_bytes(data)
