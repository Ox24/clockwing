"""Compare a compiled Clockwing guard with an independent one-edge relation.

Run on trusted generated RTL only. Yosys reads the actual circuit, including
its registers and combinational logic. The specification reads Timing.lean.
No controller or solver runs in the synthesized guard.
"""
from argparse import ArgumentParser
from hashlib import sha256
import json
from pathlib import Path
import re
import shutil
import struct
import subprocess
import tempfile

import z3 as z
from reference import Program

ROOT = Path(__file__).resolve().parents[1]
REGS = dict(tick=32, session=32, job=32, cause=4, released=1, published=1,
            saved=1, visible=1024, staged=1024)
INPUTS = dict(clk=1, reset=1, health=1, arm=1, sample_valid=1, offer_valid=1,
              arm_session=32, sample_age=32, offer_session=32, offer_job=32,
              offer_status=8, offer_data=1024)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def tool():
    name = shutil.which("yowasp-yosys") or shutil.which("yosys")
    if not name:
        raise RuntimeError("install Yosys or YoWASP Yosys")
    return name


def yosys(data):
    require(len(data) <= 128*1024 and b"\x60" not in data, "expected plain generated Verilog")
    with tempfile.TemporaryDirectory() as work:
        path = Path(work)
        (path/"gate.v").write_bytes(data)
        recipe = ("read_verilog gate.v; hierarchy -check -top cw_guard; "
                  "proc; opt; check -assert; dffunmap; check -assert; "
                  "write_json gate.json; write_smt2 -wires gate.smt2")
        subprocess.run([tool(), "-q", "-p", recipe], cwd=work, check=True, timeout=100)
        graph = json.loads((path/"gate.json").read_bytes())["modules"]
        raw = (path/"gate.smt2").read_text(encoding="utf-8")
    require(set(graph) == {"cw_guard"}, "unexpected module graph")
    top = graph["cw_guard"]
    require(not top.get("memories"), "unexpected inferred memory")
    clock = top["ports"]["clk"]["bits"]
    storage = []
    for cell in top["cells"].values():
        typ = cell["type"]
        if typ == "$dff":
            require(cell["connections"]["CLK"] == clock and int(cell["parameters"]["CLK_POLARITY"], 2) == 1,
                    "all registers must use the same rising edge")
            storage.extend(cell["connections"]["Q"])
        else:
            require(typ in {"$add", "$mux", "$pmux", "$and", "$eq", "$ne", "$logic_and",
                            "$logic_or", "$logic_not", "$reduce_bool", "$reduce_or", "$reduce_and",
                            "$not", "$lt", "$le", "$gt", "$ge", "$or", "$xor", "$sub"},
                    "unexpected circuit cell "+typ)
    expected = [n for key in REGS for n in top["netnames"][key]["bits"]]
    require(len(storage) == len(set(storage)) == sum(REGS.values()) and set(storage) == set(expected),
            "unexpected set of sequential bits")
    for kind, desc in (("register", REGS), ("input", INPUTS)):
        got = {n:int(w) for n,w in re.findall(r"^; yosys-smt2-"+kind+r" (\S+) (\d+)$", raw, re.M)}
        require(got == desc, "unexpected "+kind+" interface")
    require(not re.search(r"^; yosys-smt2-(assume|assert|cover) ",raw,re.M),
            "embedded properties not allowed")
    return raw


class Contract:
    def __init__(self, timing):
        obj = Program(timing)
        _, self.period, phase = struct.unpack_from("<3I", obj.words)
        matches = re.findall(rb"^  response xs (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) ",timing,re.M)
        require(len(matches) == 1, "expected one checked task response")
        count, unit, jitter, fixed, tail, deadline = map(int,matches[0])
        require((count,tail,deadline) == (obj.n,obj.commit,obj.deadline), "inconsistent timing evidence")
        self.cut = jitter + fixed + unit*count
        self.due = self.cut + tail
        self.first = (-phase)%self.period
        self.fresh = obj.fresh
        require(0 < self.cut < self.due <= min(self.fresh,deadline) and self.due < self.period,
                "unsuitable guard schedule")
        self.fallback = int.from_bytes(obj.initial[128:256],"little")
        self.ports = obj.outputs

    def valid(self, image):
        terms, mapped = [], set()
        for at,(size,lo,hi,_) in self.ports.items():
            value = z.Extract(8*(at+size)-1,8*at,image)
            mapped.update(range(at,at+size))
            if size == 1:
                terms.append(z.Or(value == 0, value == 1))
            else:
                terms.extend([value >= lo, value <= hi])
        for i in set(range(128))-mapped:
            terms.append(z.Extract(8*i+7,8*i,image) == 0)
        return z.And(terms)


def variables(prefix, widths):
    return {k:z.Bool(prefix+k) if n==1 else z.BitVec(prefix+k,n) for k,n in widths.items()}


def relation(data, before, after):
    declarations, bindings = {}, []
    for state, fields in [("s",before),("t",after)]:
        bindings.append(f"(declare-const {state} |cw_guard_s|)")
        for key, var in fields.items():
            declarations[str(var)] = var
            bindings.append(f"(assert (= {var} (|cw_guard_n {key}| {state})))")
    bindings.append("(assert (|cw_guard_t| s t))")
    bindings.append("(assert (and (|cw_guard_h| s) (|cw_guard_h| t)))")
    return z.parse_smt2_string(data+"\n"+"\n".join(bindings), decls=declarations)


def priority(pairs, default):
    result = default
    for condition,value in reversed(pairs):
        result = z.If(condition,value,result)
    return result


def spec(c, b):
    # Derive the guards from independent Boolean predicates. Age is
    # computed in 33 bits rather than by reusing the hardware threshold.
    tick, req, arm, saved = (b[k] for k in ("tick","offer_valid","arm","saved"))
    start = tick == 0
    due = tick == c.due
    idle = b["cause"] != 0
    ticket = z.And(b["offer_session"]==b["session"], b["offer_job"]==b["job"])
    rearm = z.And(idle,start,z.UGT(b["arm_session"],b["session"]),z.Not(req))
    window = z.And(z.UGE(tick,1),z.ULE(tick,c.cut))
    age_ok = z.ULE(z.ZeroExt(1,b["sample_age"]) + c.due,c.fresh)
    reason = priority([
        (z.Not(b["health"]),2), (z.And(arm,z.Not(rearm)),3),
        (z.And(idle,z.Not(arm)),b["cause"]),
        (z.And(start,z.Not(arm),b["job"]==-1),6),
        (z.And(start,z.Not(b["sample_valid"])),4),
        (z.And(start,z.Not(age_ok)),5),
        (z.And(req,z.Not(window)),7), (z.And(req,saved),8),
        (z.And(req,z.Not(ticket)),9), (z.And(req,b["offer_status"]!=0),10),
        (z.And(req,z.Not(c.valid(b["offer_data"]))),11),
        (z.And(due,z.Not(saved)),12)
    ],z.BitVecVal(0,4))
    ok = z.And(z.Not(b["reset"]),reason==0)
    release = z.And(ok,start)
    publish = z.And(ok,due)
    latch = z.And(ok,z.Not(start),z.Not(due),z.Or(req,saved))
    return dict(
        tick=z.If(b["reset"],c.first,z.If(tick==c.period-1,0,tick+1)),
        session=z.If(b["reset"],0,z.If(z.And(release,arm),b["arm_session"],b["session"])),
        job=z.If(b["reset"],0,z.If(release,z.If(arm,0,b["job"]+1),b["job"])),
        cause=z.If(b["reset"],1,reason),
        released=release, published=publish, saved=latch,
        staged=z.If(latch,z.If(req,b["offer_data"],b["staged"]),0),
        visible=z.If(z.Or(z.Not(ok),arm),c.fallback,z.If(due,b["staged"],b["visible"])))


def invariant(c, s):
    """Region containing reset and closed under each edge, including faults.

    The saved bit is meaningful only between receipt and publication.
    The counter currently names the *next* edge.
    """
    ok = s["cause"] == 0
    return z.And(
        z.ULT(s["tick"], c.period), z.ULE(s["cause"], 12), c.valid(s["visible"]),
        z.Implies(ok, s["session"] != 0),
        z.Implies(z.Not(ok), s["visible"] == c.fallback),
        z.Implies(s["released"], z.And(ok, s["tick"] == 1, z.Not(s["published"]))),
        z.Implies(s["published"], z.And(ok, s["tick"] == (c.due+1)%c.period, z.Not(s["saved"]))),
        z.If(s["saved"], z.And(ok, z.UGE(s["tick"],2), z.ULE(s["tick"],c.due),
                                c.valid(s["staged"])), s["staged"] == 0))


def obligations(c, b, a):
    """Direct queries against the circuit, independent of the full spec comparison.

    Each expression describes a counterexample. No transition hypotheses
    from spec() are asserted. Invariant closure justifies its use on traces.
    """
    inv, post = invariant(c,b), invariant(c,a)
    active = z.And(inv,z.Not(b["reset"]))
    stable = z.And(b["session"] == a["session"], b["job"] == a["job"])
    accepted = z.And(stable,b["health"],z.Not(b["arm"]),b["cause"]==0,
                     z.UGE(b["tick"],1),z.ULE(b["tick"],c.cut),b["offer_valid"],
                     b["offer_session"]==b["session"],b["offer_job"]==b["job"],
                     b["offer_status"]==0,c.valid(b["offer_data"]),a["staged"]==b["offer_data"])
    carried = z.And(stable,z.Not(b["offer_valid"]),b["staged"]==a["staged"])
    quiet_due = z.And(b["health"],b["cause"]==0,b["tick"]==c.due,
                      z.Not(b["arm"]),z.Not(b["offer_valid"]))
    correct_pub = z.And(quiet_due,b["saved"],stable,a["visible"]==b["staged"])
    # Interpret one classified event as in proofs/Guard.lean. At the
    # publication tick a new offer is already outside the allowed window.
    interval = z.And(z.UGE(b["tick"],1),z.ULE(b["tick"],c.due))
    data_ok = z.And(b["offer_session"]==b["session"],b["offer_job"]==b["job"],
                    b["offer_status"]==0,c.valid(b["offer_data"]))
    stopped = z.Or(b["cause"]!=0,z.Not(b["health"]),b["arm"],
                   z.And(b["offer_valid"],z.Or(z.Not(data_ok),b["saved"],z.UGT(b["tick"],c.cut))))
    pending = z.And(z.Not(stopped),z.Or(b["saved"],b["offer_valid"]))
    terminal = b["tick"]==c.due
    consistent = z.And(a["published"]==z.And(terminal,pending),
                       a["saved"]==z.And(z.Not(terminal),pending),
                       (a["cause"]!=0)==z.Or(stopped,z.And(terminal,z.Not(pending))))
    supervised = z.And(b["arm"],b["health"],b["sample_valid"],b["tick"]==0,
                       z.UGT(b["arm_session"],b["session"]),a["session"]==b["arm_session"],
                       z.Not(b["offer_valid"]),z.ULE(b["sample_age"],c.fresh-c.due),
                       a["job"]==0,a["released"],a["visible"]==c.fallback)
    return {
        "reset": z.And(b["reset"],z.Not(post)),
        "preservation": z.And(active,z.Not(post)),
        "origin": z.And(active,a["saved"],z.Not(z.If(b["saved"],carried,accepted))),
        "window": z.And(active,interval,z.Not(consistent)),
        "publication": z.And(active,a["published"],z.Not(correct_pub)),
        "missing": z.And(active,quiet_due,z.Not(b["saved"]),a["cause"]!=12),
        "hold": z.And(active,a["cause"]==0,z.Not(b["arm"]),z.Not(a["published"]),a["visible"]!=b["visible"]),
        "rearm": z.And(active,b["cause"]!=0,a["cause"]==0,z.Not(supervised)),
        "health": z.And(active,z.Not(b["health"]),a["cause"]!=2),
    }


class Disagreement(ValueError):
    def __init__(self, names, model, before):
        self.fields=names
        self.input={n:str(model.eval(before[n],model_completion=True))
                    for n in ("tick","cause","job","session","arm","reset","health","sample_age","offer_valid")}
        super().__init__(f"RTL differs in {names} on {self.input}")


def validate(rtl, timing):
    c = Contract(timing)
    data = yosys(rtl)
    b = variables("before_",REGS|INPUTS)
    a = variables("after_",REGS)
    model = z.Solver()
    model.set(timeout=30_000)
    model.add(relation(data,b,a))
    expected = spec(c,b)
    # These are satisfiable one-edge controls. They are assumptions only
    # on the individual SAT queries, never on the universal comparison.
    controls = {
        "reset": z.And(b["reset"],a["cause"]==1,a["visible"]==c.fallback),
        "arm": z.And(b["cause"]==1,b["arm"],a["released"]),
        "last_offer": z.And(b["tick"]==c.cut,b["offer_valid"],a["saved"]),
        "publish": z.And(b["tick"]==c.due,a["published"]),
        "silence": z.And(b["cause"]==0,b["tick"]==c.due,z.Not(b["saved"]),a["cause"]==12)
    }
    mismatches = [a[name]!=expected[name] for name in REGS]
    verdict = model.check(z.Or(mismatches))
    if verdict == z.sat:
        m=model.model()
        raise Disagreement([n for n,expr in zip(REGS,mismatches) if z.is_true(m.eval(expr))],m,b)
    require(verdict == z.unsat, "indeterminate comparison")
    claims = obligations(c,b,a)
    for name,query in claims.items():
        verdict = model.check(query)
        if verdict == z.sat:
            raise Disagreement([name],model.model(),b)
        require(verdict==z.unsat, "indeterminate circuit property "+name)
    inv = invariant(c,b)
    for name,query in controls.items():
        require(model.check(inv,query)==z.sat, "no circuit witness for "+name)
    return dict(cutoff=c.cut, publish=c.due, period=c.period, max_age_at_release=c.fresh-c.due,
                rtl_sha256=sha256(rtl).hexdigest(), register_bits=sum(REGS.values()),
                witnesses={key:"sat" for key in controls}, transition_mismatch="unsat",
                property_counterexamples={key:"unsat" for key in claims})


def suite(kit=False, timed=False):
    runs={}
    for folder in (("timed",) if timed else ("examples","networks")):
        for src in sorted((ROOT/folder).glob("*.cw")):
            path = folder if folder != "examples" else ""
            directory = ROOT/path/"generated" if kit else ROOT/"dist"/path
            directory = directory/src.stem
            result = validate((directory/"guard.v").read_bytes(),(directory/"Timing.lean").read_bytes())
            runs[src.stem]=result
            print(src.stem, result["register_bits"], "bits, schedule", result["cutoff"], result["publish"], "checked")
    return runs


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("rtl",type=Path,nargs="?")
    parser.add_argument("timing",type=Path,nargs="?")
    parser.add_argument("--compare",type=Path)
    parser.add_argument("--output",type=Path)
    parser.add_argument("--timed",action="store_true",help="check the two clocked tasks")
    parser.add_argument("--kit",action="store_true",help="use the unpacked kit's generated files")
    args = parser.parse_args()
    if bool(args.rtl)!=bool(args.timing) or (args.rtl and (args.kit or args.timed)):
        parser.error("supply a gate.v with the trusted Timing.lean or neither")
    if args.rtl:
        result = validate(args.rtl.read_bytes(),args.timing.read_bytes())
        print("No mismatched transition or property violation found. All five one-edge witnesses exist.")
    else:
        result = suite(args.kit, args.timed)
    if args.compare:
        require(json.loads(args.compare.read_bytes())==result,"changed guard evidence")
    if args.output:
        args.output.write_bytes((json.dumps(result,sort_keys=True,indent=2)+"\n").encode())


if __name__=="__main__":
    main()
