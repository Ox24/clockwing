"""Check both source readers against a hand-labelled acceptance corpus.

The independent process consumes bytes. No compiler output, proof template,
or expected decision is passed to the Lean reader.
"""
import argparse
from pathlib import Path
import json
import os
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
SUITE = ROOT / "programs"


def module_variants():
    first = ("module A { fn local(x: bool)->bool {return !x;} "
             "export fn f(x:bool)->bool {return local(x);} }")
    second = ("module B { import A.f as flip; fn local(x:bool)->bool {return flip(x);} "
              "export fn f(x:bool)->bool {return !local(x);} }")
    family = ("module C { export fn head[N in 1..=3](xs:[u8;N])->u8 {return xs[0];} }")
    client = " fn call(x:bool)->bool {return f(x);}"
    for label, src, ok in [
        ("export only", first, True),
        ("private helper", first + " import A.local;", False),
        ("unknown member", first + " import A.other;", False),
        ("unknown owner", first + " import C.f;", False),
        ("forward dependency", second + first, False),
        ("named dependency", first + second, True),
        ("implicit re-export", first + second + "import B.flip;", False),
        ("sibling import hidden", first + second + " fn g(x:bool)->bool{return flip(x);}", False),
        ("same export", first + second + "import A.f; import B.f;", False),
        ("two aliases", first + second + "import A.f as l; import B.f as r;"
         "fn g(x:bool)->bool{return l(x) != r(x);}", True),
        ("no auto-import", first + client, False),
        ("no forward import", first + client + "import A.f;", False),
        ("explicit", first + "import A.f;" + client, True),
        ("qualified source", first + client.replace("f(x)", "A.f(x)"), False),
        ("duplicate", first + first, False),
        ("no public", first.replace("export ", ""), False),
        ("local forward", first.replace("!x", "f(x)"), False),
        ("local recursion", first.replace("!x", "local(x)"), False),
        ("self import", first.replace("fn local", "import A.f; fn local"), False),
        ("local duplicate", first.replace("fn f", "fn local"), False),
        ("import collision", first + second.replace("as flip", "as local"), False),
        ("nested", first.replace("fn local", second + "fn local"), False),
        ("empty", "module X {}", False),
        ("only imports", first + "module X { import A.f; }", False),
        ("data only", "module X { type T=u8; export fn g(x:T)->T {return x;} }", False),
        ("root export", "export fn g(x:bool)->bool {return x;}", False),
        ("ordinary identifiers", "fn module(import:bool)->bool {let export=import;return export;}"
         "fn as(x:bool)->bool {return module(x);}", True),
        ("alias conflicts constant", first + "const alias=0; import A.f as alias;", False),
        ("alias conflicts type", first + "type alias=u8; import A.f as alias;", False),
        ("declaration conflicts alias", first + "import A.f as alias; type alias=u8;", False),
        ("same name after close", first + "fn local(x:u8)->u8 {return x;}", True),
        ("duplicate import", first + "import A.f; import A.f;", False),
        ("reserved alias", first + "import A.f as true;", False),
        ("terminator", first + "import A.f", False),
        ("after shared type", "type T=bool; " + first.replace("bool","T"), True),
        ("after root", "fn g(x:u8)->u8{return x;}" + first, False),
        ("after import", first + " import A.f; " + family, False),
        ("entry", first + "import A.f as go; entry go deadline 1ms fallback false;", True),
        ("non-imported entry", first + "entry f deadline 1ms fallback false;", False),
        ("family alias", family + "import C.head as getFirst; entry getFirst[2] deadline 1ms fallback 0;", True),
        ("family client", family + "import C.head; fn g[N in 1..=3](x:[u8;N])->u8 {return head[N](x);}", True),
        ("family without argument", family + "import C.head; fn g(x:[u8;2])->u8 {return head(x);}", False),
        ("family bad size", family + "import C.head; fn g(x:[u8;4])->u8 {return head[4](x);}", False),
        ("family own binder", family.replace("head[", "N["), False),
        ("family private", family.replace("export fn", "fn").replace(";} }", ";} export fn f()->u8{return 0;} }") +
         "import C.head;", False),
        ("no access to later top-level names", first.replace("!x","later(x)") +
         "fn later(x:bool)->bool{return x;}",False),
        ("inactive invalid helper", first.replace("!x","8").replace("return local(x)","return x"),False),
        ("call syntax only", first+"import A.f; fn g(f:bool)->bool {return f(f);}",True),
        ("independent cells", "module X {export fn g(x:bool)->bool {state a:bool=false; let p=a;a=x;return p;}}"
         "import X.g as previous; import X.g as prior; fn both(x:bool)->bool {let u=step previous(x);"
         "let v=step prior(!x); return u==v;}", True),
    ]:
        yield "module " + label, src, ok
    for limit in (16, 17):
        yield f"module count {limit}", "".join(
            f"module M{i} {{export fn a(b:bool)->bool{{return b;}}}}" for i in range(limit)), limit == 16
    for limit in (127, 128):
        yield f"module imports {limit}", (first + "module Later {" + "".join(
            f"import A.f as a{i};" for i in range(limit)) + "export fn z(x:bool)->bool{return x;}}"), limit == 127
    for size in (48, 49):
        a, b = "A"*size, "b"*size
        yield f"module name length {size}", (
            f"module {a} {{export fn {b}[N in 128..=128](x:bool)->bool{{return x;}}}}"
            f"import {a}.{b} as use; entry use[128] deadline 1ms fallback false;"), size == 48
    source = (ROOT / "projects/features")
    yield "module features", "\n".join((source / (name + ".cw")).read_text(encoding="utf-8")
                                      for name in ("peak", "travel", "main")), True


def variants():
    yield from module_variants()
    for path in sorted(SUITE.glob("*.cw")):
        yield path.stem, path.read_text(encoding="utf-8"), True
    # A transformation binds a value, produces one value per input and
    # retains the enclosing path condition. It never pads a missing item.
    for title, source, valid in [
        ("captured offset","fn add(xs:[u8;2],b:u8)->[i32;2]{return map x in xs {x+b};}",True),
        ("signed","fn f()->[i8;4]{return map i in -3..1{i};}",True),
        ("minimum signed","fn f()->[i32;2]{return map i in -2147483648..-2147483646{i};}",True),
        ("single position","fn f()->[bool;1]{return map i in 2..3{i>0};}",True),
        ("bounded singleton","fn f(n:int[2..=2])->[i32;2]{return map i in 0..n{i};}",True),
        ("rebind","fn f()->[u8;2]{let a=map i in 0..2{i};let i=3;return map x in a{x+i};}",True),
        ("helper called map","fn map(x:i8)->i8{return x;}fn f()->[i8;2]{return map i in 0..2{map(i)};}",True),
        ("field name","struct P{map:u8}fn f(p:P)->u8{return p.map;}",True),
        ("contract","fn f(xs:[bool;2])->[bool;2] ensures{result==map x in xs{!x}}{return map b in xs{!b};}",True),
        ("aggregates","struct P{x:i8,y:i8}fn f(xs:[P;2])->[P;2]{return map p in xs{P{x:p.y,y:p.x}};}",True),
        ("nested","fn f(xs:[u8;2])->[[i32;2];2]{return map x in xs{map y in xs{x+y}};}",True),
        ("payload","enum D{A(i8),B}fn f(xs:[D;2])->[i8;2]{return map x in xs{match x{D.A(v)=>v,D.B=>0}};}",True),
        ("recoverable division","fn f(xs:[i32;2],d:i32)->[i32?;2]{return map x in xs{checked_div(x,d)};}",True),
        ("safe indexing","fn f(xs:[u8;2])->[u8?;4]{return map i in -1..3{get(xs,i)};}",True),
        ("selection","fn f(xs:[u8;2],on:bool)->[i32;2]{return if on {map x in xs{x+1}}else{[0;2]};}",True),
        ("reduction","fn f(xs:[u8;2])->i32{return sum y in map x in xs{x*x}{y};}",True),
        ("array state","fn f(xs:[u8;2])->[i32;2]{state s:[i32;2]=[0;2];let was=s;s=map x in xs{x+1};return was;}",True),
        ("array update","fn f()->[i32;4]{var out=map i in 0..4{i};out[3]+=1;return out;}",True),
        ("max width","fn f()->i32{let data=map i in 0..128{i};return data[127];}",True),
        ("scalar source","fn f(x:u8)->[i32;1]{return map n in x{n};}",False),
        ("variable start","fn f(n:int[0..=2])->[i8;2]{return map i in n..2{i};}",False),
        ("variable stop","fn f(n:int[0..=2])->[i8;2]{return map i in 0..n{i};}",False),
        ("variable stop in inactive path","fn f(n:int[0..=2])->[i8;2]{return if false{map i in 0..n{i}}else{[0;2]};}",False),
        ("relative range","fn f(n:int[0..=3])->[i8;2]{return map i in n..n+2{i};}",False),
        ("empty","fn f()->i32{return len(map i in 3..3{i});}",False),
        ("reversed","fn f()->i32{return len(map i in 3..1{i});}",False),
        ("length","fn f()->[u8;2]{return map i in 0..3{i};}",False),
        ("slot limit","fn f()->i32{return len(map i in 0..65{[i;2]});}",False),
        ("range limit","fn f()->i32{return len(map i in 0..129{i});}",False),
        ("expansion limit","fn f()->i32{return len(map i in 0..128{len(map j in 0..64{j})});}",False),
        ("shadow","fn f(x:u8)->[u8;2]{return map x in 0..2{x};}",False),
        ("escape","fn f()->u8{let a=map x in 0..2{x};return x;}",False),
        ("self reference","fn f()->[u8;2]{return map x in x{x};}",False),
        ("bad index","fn f(xs:[u8;2])->[u8;2]{return map i in 1..3{xs[i]};}",False),
        ("bad sum type","fn f(xs:[u8;2])->[bool;2]{return map x in xs{x};}",False),
        ("operation budget","fn f(xs:[u8;2])->[i32;2] budget 1 ops{return map x in xs{x+1};}",False),
        ("missing body","fn f()->[i32;2]{return map x in 0..2;}",False),
        ("missing binder","fn f()->[i32;2]{return map in 0..2{0};}",False),
        ("empty body","fn f()->[i32;2]{return map x in 0..2{};}",False),
        ("recursive call","fn f()->i32{return len(map i in 0..2{f()});}",False),
        ("unhandled failure","fn f(xs:[i32;2])->[i32;2]{return map x in xs{checked_div(x,2)};}",False),
        ("bad overflow","fn f(xs:[i32;2])->[i32;2]{return map x in xs{x+1};}",False),
    ]:
        yield "map "+title,source,valid
    # Variants have one nominal tag. Only the selected payload is visible.
    tags="enum E { A(u8), B(bool), C } "
    typed="fn project(x:E)->u8 {return match x {E.A(k)=>k,E.B(b)=>if b {1}else{0},E.C=>2,};}"
    for label, src, ok in [
        ("varied payload types",typed,True),
        ("case label alias","type F=E; fn id(x:F)->E {return x;} fn wrap()->F{return id(F.A(6));}",True),
        ("disjoint case variables",typed.replace("(b)","(k)").replace("if b","if k"),True),
        ("variant literal","const X=E.A(1+2); fn f()->E{return X;}",True),
        ("nominal payload in option","fn f(x:E)->E?{return some(x);}",True),
        ("optional payload in sum","enum F{Yes(u8?),No}fn f()->F{return F.Yes(none(u8));}",True),
        ("input payload in sum","fn f(x:u8)->E{return E.A(x);}",True),
        ("data constructor in contract","fn f(x:u8)->E ensures{result==E.A(x)}{return E.A(x);}",True),
        ("variant equality","fn f(x:E,y:E)->bool{return x==y;}",True),
        ("tagged record","struct P{v:E,w:u8}fn f(x:P)->E{return x.v;}",True),
        ("record in payload","struct P{x:u8}enum T{Pt(P),Stop}fn f(p:T)->u8{return match p{T.Pt(q)=>q.x,T.Stop=>0};}",True),
        ("variant array","fn f(x:E)->[E;2]{return [x,E.B(true)];}",True),
        ("nested variant","enum F{Some(E),Other}fn put(x:u8)->F{return F.Some(E.A(x));}",True),
        ("old and next variant","fn save(x:E)->E ensures{result==v && after(v)==x}{state v:E=E.B(true);let old=v;v=x;return old;}",True),
        ("stateful variant instance","fn delay(x:E)->E{state y:E=E.A(2);let t=y;y=x;return t;}fn f(x:E)->E{let a=step delay(x);return a;}",True),
        ("data statement return","fn f(x:E)->u8{match x{E.A(k)=>{return k;},E.C=>{},E.B(b)=>{if b{return 2;}}}return 0;}",True),
        ("guarded index from payload","enum F{Index(int[0..=2]),Empty}fn f(x:F)->u8{return match x{F.Empty=>0,F.Index(i)=>[2,3,4][i]};}",True),
        ("unit fallback","fn id(x:E)->E{return x;}entry id deadline 1ms fallback E.C;",True),
        ("data fallback","fn id(x:E)->E{return x;}entry id deadline 1ms fallback E.A(3+4);",True),
        ("first label bare","enum F{Bare,V(E)}fn x()->F{return F.Bare;}",True),
        ("data last label","enum F{Bare,V(E)}fn x()->F{return F.V(E.C);}",True),
        ("positive and negative fields","enum G{P(int[3..=4]),N(int[-7..=-1])}fn f()->G{return G.P(3);}",True),
        ("variant in family","fn f[N in 1..=4](e:E)->[E;N]{return [e;N];}",True),
        ("typed wildcard omitted","fn f(e:E)->bool{return match e{E.A=>true,E.B(b)=>b,E.C=>false};}",False),
        ("lost result path",typed.replace("E.C=>2,",""),False),
        ("duplicate bound label",typed.replace("E.C=>2","E.A(a)=>a"),False),
        ("duplicate name","enum F{K,K(E)}fn f()->E{return E.C;}",False),
        ("unknown variant type","enum F{K(Missing),Z}fn f()->E{return E.C;}",False),
        ("recursive variant","enum F{K(F),Z}fn f()->E{return E.C;}",False),
        ("variant too wide","enum F{K([i32;128])}fn f()->E{return E.C;}",False),
        ("tag exceeds aggregate","enum F{K([u8;64]),L([i32;64])}fn f()->E{return E.C;}",False),
        ("payload expected","fn f()->E{return E.A;}",False),
        ("empty payload","fn f()->E{return E.A();}",False),
        ("extra payload","fn f()->E{return E.A(1,2);}",False),
        ("incorrect case type","fn f()->E{return E.A(false);}",False),
        ("wrong payload shape","fn f()->E{return E.A([1,2]);}",False),
        ("out of range payload","fn f()->E{return E.A(256);}",False),
        ("inactive bad constructor","fn f()->E{return if false {E.A(-1)} else {E.C};}",False),
        ("unit takes no payload","fn f()->E{return E.C(2);}",False),
        ("binding on bare case",typed.replace("E.C=>","E.C(d)=>"),False),
        ("bind second name",typed.replace("(k)","(k,y)"),False),
        ("shadow input under match",typed.replace("(k)=>k","(x)=>x"),False),
        ("shadow constant in arm","const k=4;"+typed,False),
        ("leaked case payload",typed.replace("E.C=>2","E.C=>k"),False),
        ("cannot update payload name","fn f(x:E)->E{match x{E.A(k)=>{k=3;},E.B(b)=>{},E.C=>{}}return x;}",False),
        ("numeric tag forbidden","fn f(x:E)->bool{return x==1;}",False),
        ("cross sum comparison","enum N{A(u8),B(bool),C}fn f(x:E,y:N)->bool{return x==y;}",False),
        ("read private ordinal","fn f(x:E)->u8{return x.tag;}",False),
        ("read unselected field","fn f(x:E)->u8{return x.A;}",False),
        ("write unselected field","fn f(x:E)->E{var v=x;v.A=1;return v;}",False),
        ("record syntax cannot forge tag","fn f()->E{return E{A:1};}",False),
        ("nonconstant variant payload","fn g()->u8{return 0;}const X=E.A(g());fn f()->E{return X;}",False),
        ("fallback tag has declared type","fn f()->E{return E.C;}entry f deadline 1ms fallback E.B(2);",False),
    ]:
        yield label,tags+src,ok

    # Place the payload before and after the decimal boundary in the tag.
    for count in (1,2,10,11,31,32,33):
        labels=[f"K{i}" for i in range(count)]
        for pick in sorted({0,count-1}):
            names=",".join(s+"(bool)" if i==pick else s for i,s in enumerate(labels))
            arms=",".join("T."+s+("(v)=>v" if i==pick else "=>false") for i,s in reversed(list(enumerate(labels))))
            yield (f"typed label {pick} in {count}", f"enum T{{{names}}}fn f(x:T)->bool{{return match x{{{arms}}};}}", count<=32)
    # Functions resolve constants at their definitions, including in contracts.
    for label, src, ok in [
        ("forward constant in result","fn read()->u8{return LATER;}const LATER=42;entry read deadline 200us fallback 0;",False),
        ("forward constant in requirement","fn f(x:u8)->u8 requires{x<BOUND}{return x;}const BOUND=3;",False),
        ("forward constant in guarantee","fn f()->u8 ensures{result==R}{return 3;}const R=3;",False),
        ("forward array in guard","fn f(i:u8)->u8{if i<len(A){return A[i];}return 0;}const A=[4,5];",False),
        ("forward array in loop","fn f()->i32{var total=0;for x in DATA{total+=x;}return total;}const DATA=[4,5];",False),
        ("forward name via later caller","fn a()->u8{return K;}const K=1;fn b()->u8{return a();}entry b deadline 200us fallback 0;",False),
        ("forward name in size family","fn n[K in 1..=4]()->u8{return K+LATER;}const LATER=4;",False),
        ("forward value in alias","const X=FUTURE;const FUTURE=1;fn f()->u8{return X;}",False),
        ("earlier parameter later global","fn f(Y:u8)->u8{return Y;}const Y=1;fn g()->u8{return f(Y);}",True),
        ("earlier binding later global","fn f()->u8{let X=3;return X;}const X=1;fn g()->u8{return f()+X;}",True),
        ("restored after early call","const A=11;fn a()->u8{return A;}const B=7;fn b()->u8{return a()+B;}",True),
        ("same token in distinct roles","fn n[K in 1..=4]()->u8{return K;}const K=2;fn g()->u8{return n[4]()+K;}",True),
        ("later name available at entry","fn f()->u8{return 3;}const X=1;entry f deadline (100+X)us fallback X;",True),
        ("earlier constant in length guard","const A=[4,5];fn f(i:u8)->u8{if i<len(A){return A[i];}return 0;}",True),
    ]:
        yield label,src,ok
    # Specialize every declared size including those the entry never uses.
    fam = "fn first[N in 1..=4](xs:[u8;N])->u8 {return xs[0];} "
    for label, src, ok in [
        ("every length independent",fam,True),
        ("select concrete size",fam+"entry first[3] deadline 250us fallback 0;",True),
        ("size through another family",fam+"fn wrap[K in 1..=3](xs:[u8;K])->u8 {return first[K](xs);}",True),
        ("named lower upper and call","const LO=1;const HI=4;"+fam.replace("1..=4","LO..=HI")+"entry first[HI] deadline 250us fallback 0;",True),
        ("size in return type","fn repeat[N in 2..=4](x:i8)->[i8;N]{return [x;N];}",True),
        ("nested array size","fn get0[N in 1..=4](x:[[u8;N];2])->u8{return x[1][N-1];}",True),
        ("size as interval endpoint","fn cap[N in 1..=3](x:int[0..=N])->int[0..=N]{return x;}",True),
        ("size in contract and loop","fn steps[N in 1..=4]()->i32 ensures{result==N}{var x=0;while x<N limit N{x+=1;}return x;}",True),
        ("size in state initializer","fn stay[N in 1..=3]()->i32{state old:i32=N; return old;}",True),
        ("step specialized twice","fn prev[N in 1..=2](x:u8)->u8{state last:u8=N;let y=last;last=x;return y;} fn pair(a:u8)->[u8;2]{let x=step prev[1](a);let y=step prev[2](a);return [x,y];}",True),
        ("size across first decimal boundary","fn size[N in 9..=11]()->u8{return N;}entry size[010] deadline 1ms fallback 0;",True),
        ("maximum size and family","fn size[N in 97..=128]()->u8{return N;}entry size[100] deadline 1ms fallback 0;",True),
        ("binder reused after declaration",fam+"const N=3;fn p()->u8{return first[N]([N;N]);}",True),
        ("size not needed for array indexing",fam+"fn select(xs:[u8;4],i:int[0..=3])->u8{return xs[i];}",True),
        ("minimum size zero",fam.replace("1..=4","0..=4"),False),
        ("size too high","fn size[N in 129..=129]()->u8{return N;}",False),
        ("too many sizes","fn size[N in 1..=33]()->u8{return N;}",False),
        ("reversed size bounds",fam.replace("1..=4","2..=1"),False),
        ("open size range",fam.replace("1..=4","1..4"),False),
        ("missing size binder",fam.replace("N in ",""),False),
        ("size shadows constant","const N=1;"+fam,False),
        ("size shadows function",fam.replace("first","N"),False),
        ("field may reuse constant","const K=1;struct R{K:i8}fn field(p:R)->i8{return p.K;}",True),
        ("local hides array size","const K=1;fn g()->u8{let K=2;return [0;K][0];}",False),
        ("argument hides static argument","const K=1;"+fam+"fn g(K:u8)->u8{return first[K]([K]);}",False),
        ("state hides constant","const K=1;fn g()->u8{state K:u8=2;return K;}",False),
        ("loop hides constant","const K=1;fn g()->u8{for K in 0..1{}return 1;}",False),
        ("reduction hides constant","const K=1;fn g()->u8{return sum K in 0..1{K};}",False),
        ("value arm hides constant","const K=1;fn g(x:u8?)->u8{return match x{some(K)=>K,none=>0};}",False),
        ("block arm hides constant","const K=1;fn g(x:u8?)->u8{match x{some(K)=>{return K;},none=>{return 0;}}}",False),
        ("argument shadows size",fam.replace("xs","N"),False),
        ("local shadows size",fam.replace("return","let N=1;return"),False),
        ("write to static size",fam.replace("return","N=3;return"),False),
        ("binder escapes",fam+"fn bad()->u8{return N;}",False),
        ("another family of same name",fam+fam.replace("1..=4","5..=6"),False),
        ("family and plain function",fam+"fn first()->u8{return 0;}",False),
        ("plain and family","fn first()->u8{return 0;}"+fam,False),
        ("specialization needs literal or constant",fam+"fn bad(x:u8)->u8{return first[x]([1]);}",False),
        ("expression as size",fam+"fn call()->u8{return first[1+1]([1,2]);}",True),
        ("too many dimensions",fam.replace("1..=4","1..=4,K in 1..=4"),False),
        ("self family call",fam.replace("return xs[0]","return first[1]([1])"),False),
        ("later family call","fn bad()->u8{return first[1]([1]);}"+fam,False),
        ("wrong size argument",fam+"fn bad()->u8{return first[2]([1]);}",False),
        ("incomplete specialization",fam+"fn bad()->u8{return first([1]);}",False),
        ("missing entry size",fam+"entry first deadline 1ms fallback 0;",False),
        ("entry size out of bounds",fam+"entry first[5] deadline 1ms fallback 0;",False),
        ("ordinary function indexed","fn normal()->u8{return 0;}entry normal[1] deadline 1ms fallback 0;",False),
        ("dead member out of range",fam.replace("xs[0]","xs[1]")+"entry first[3] deadline 1ms fallback 0;",False),
        ("dead member over budget",fam.replace("u8 {","u8 budget 2 ops {")+"entry first[1] deadline 1ms fallback 0;",False),
        ("instance capacity","".join(f"fn z{i}[N in 1..=32]()->u8{{return N;}}" for i in range(5)),False),
    ]:
        yield label, src, ok
    # Each valid constant is forced through a singleton return type, so
    # matching operation counts alone cannot hide a wrong arithmetic answer.
    for expression, expected in [
        ("1+2*3",7), ("(1+2)*3",9), ("1-2-3",-4), ("30/4/2",3),
        ("-9/4",-2), ("9/-4",-2), ("-9/-4",2), ("-9%4",-1),
        ("9%-4",1), ("-9%-4",-1), ("-9%4*3+1",-2), ("-(3+4)",-7),
        ("-2147483648%-1",0), ("-2147483648/1",-2147483648),
        ("2147483647-3",2147483644), ("3*-2--5",-1),
        ("N+len(DATA)*2",8), ("len(DATA)-N",1), ("N*(N+1)-1",5),
    ]:
        src=(f"const DATA=[4,5,6];const N=2;const A={expression};"
             f"fn value()->int[{expected}..={expected}]{{return A;}}")
        yield f"constant {expression}",src,True
        yield f"constant range {expression}",(f"const DATA=[4,5,6];const N=2;"
              f"fn value()->int[{expression}..={expression}]{{return {expected};}}"),True
    for expr in ["1/0","1%0","1/(2-2)","7%(4-2*2)","2147483647+1",
                 "2147483647+1-1", "-2147483648-1", "50000*50000/50000",
                 "-2147483648/-1","-(-2147483648)","-(2147483648)","-2147483649",
                 "true+1","1==1","len(N)","len(MISSING)","DATA*2","DATA[0]","-DATA"]:
        header="const DATA=[1,2];const N=2;"
        yield f"invalid constant {expr}",header+f"const A:i32={expr};fn f()->i32{{return A;}}",False
        yield f"invalid size {expr}",header+f"fn f(a:[u8;{expr}])->u8{{return a[0];}}",False
    array="const DATA=[2,4,8];const N=len(DATA);"
    sized=fam.replace("N","D")
    for label, src, ok in [
        ("calculated size interval","fn f[K in N-2..=N+1](p:int[1-K..=K-1])->i32{return p;}",True),
        ("calculated repetition","fn f(x:u8)->[u8;N*2]{return [x; N+N];}",True),
        ("size result of call",sized+"fn f()->u8{return first[N+1]([0;2*2]);}",True),
        ("size result in entry",sized+"entry first[(N-1)*2] deadline N*100us fallback 1+2;",True),
        ("calculated group","fn f(a:[u8;len(DATA)])->u8{return a[N-1];}",True),
        ("calculated offset bound","fn f[K in 1..=4](a:[u8;K],i:int[0..=K-1])->u8{return a[i];}",True),
        ("size-dependent state","fn f[K in 1..=4]()->[u8;K+1]{state v:[u8;K+1]=[K-1;K+1];return v;}",True),
        ("aggregate constant arithmetic","struct P{a:u8,b:i8?}const V=P{a:2*N,b:some(-N)};fn f()->P{return V;}",True),
        ("calculated loop budget","fn f()->u8 budget N*30 ops {var n=0;while n<2 limit N-1{n+=1;}return n;}",True),
        ("calculated times","fn f()->u8{return 0;}entry f every (N+1)ms deadline N*100us fresh 40+150us fallback 1+1;",True),
        ("maximum duration","fn f()->u8{return 0;}entry f deadline 4294967295us fallback 0;",True),
        ("prior constant can be negative","const A=-N;fn f()->int[A..=-1]{return A;}",True),
        ("literal buffer still indexed","fn f(a:[u8;N],i:int[0..=N-1])->u8{return a[i];}",True),
        ("call size cannot read locals",sized+"fn f()->u8{let a=1;return first[a+1]([1;2]);}",False),
        ("size cannot read state","fn f()->u8{state k:u8=1;let a=[0;k+1];return a[0];}",False),
        ("length of runtime data","fn f(x:[u8;2])->u8{let a=[1;len(x)];return a[0];}",False),
        ("zero member in family sizes","fn f[K in 1..=4](x:[i8;K-1])->i8{return 1;}",False),
        ("reversed index in family","fn f[K in 1..=4](x:int[0..=K-2])->i32{return x;}",False),
        ("unreachable bad family arithmetic","fn f[K in 1..=4](x:[i8;12/((K-2)*(K-2))])->i8{return 1;}entry f[4] deadline 1ms fallback 0;",False),
        ("division by zero in budget","fn f()->u8 budget 1/(N-3) ops {return 1;}",False),
        ("zero arithmetic limit","fn f()->u8{while false limit 3-N{}return 1;}",False),
        ("compound time overflows","fn f()->u8{return 0;}entry f deadline 2147483647+1us fallback 0;",False),
        ("premature duration unit","fn f()->u8{return 0;}entry f deadline 1ms+1us fallback 0;",False),
        ("time unit multiplication overflow","fn f()->u8{return 0;}entry f deadline (5000-N)s fallback 0;",False),
        ("initializer cannot call user code","fn a()->u8{return 0;}const V=a()+1;fn f()->u8{return V;}",False),
        ("constant arithmetic in call exceeds family",sized+"fn f()->u8{return first[N*2]([1;6]);}",False),
        ("array size from later constant","type T=[u8;LAST+1];const LAST=3;fn f(x:T)->u8{return x[0];}",False),
        ("enum constant is not an integer","enum E{A,B}const D=E.A;type T=[u8;D+1];fn f()->u8{return 1;}",False),
    ]:
        yield label,array+src,ok
    # Each arm is a separate lexical scope. Expressions and statement
    # bodies share the label checks but have distinct result rules.
    header = ("enum E {A,B} enum F {A,B} "
              "fn cases(t:E,x:u8?)->u8 {")
    for title, body, valid in [
        ("enum all return", "match t {E.B=>{return 1;},E.A=>{return 0;}}", True),
        ("optional all return", "match x {none=>{return 0;},some(n)=>{return n;},}", True),
        ("optional fallthrough", "var y=0;match x {some(n)=>{y=n;},none=>{}}return y;", True),
        ("optional continuation scope", "match x {none=>{return 0;},some(n)=>{}}let n=1;return n;", True),
        ("nested cases", "match t {E.A=>{match x{none=>{return 0;},some(v)=>{return v;}}},E.B=>{}}return 5;", True),
        ("separate locals", "match t {E.A=>{let v=1;},E.B=>{let v=2;}}return 0;", True),
        ("empty arms", "match t {E.B=>{},E.A=>{},}return 0;", True),
        ("transfers in arms", "for e in [t,t]{match e{E.A=>{continue;},E.B=>{break;}}}return 3;", True),
        ("captured label", "var a=t;match a{E.A=>{a=E.B;},E.B=>{return 2;}}return 3;", True),
        ("single tag", "match t{E.A=>{}}return 0;", False),
        ("missing option case", "match x{none=>{}}return 0;", False),
        ("duplicate label", "match t{E.A=>{},E.A=>{}}return 0;", False),
        ("duplicate empty", "match x{none=>{},none=>{}}return 0;", False),
        ("two label types", "match t{E.A=>{},F.B=>{}}return 0;", False),
        ("wrong label type", "match t{F.A=>{},F.B=>{}}return 0;", False),
        ("wrong optional type", "match t{some(v)=>{},none=>{}}return 0;", False),
        ("wrong enum subject", "match x{E.A=>{},E.B=>{}}return 0;", False),
        ("case needs block", "match t{E.A=>1,E.B=>{return 2;}}return 0;", False),
        ("case needs comma", "match t{E.A=>{}E.B=>{}}return 0;", False),
        ("empty match", "match t{}return 0;", False),
        ("fallthrough after partial return", "match t{E.A=>{return 1;},E.B=>{}}", False),
        ("unreachable match tail", "match x{some(z)=>{return z;},none=>{return 2;}}return 0;", False),
        ("payload shadow", "match x{some(t)=>{},none=>{}}return 0;", False),
        ("payload leak", "match x{some(v)=>{},none=>{return 1;}}return v;", False),
        ("payload in another arm", "match x{some(v)=>{},none=>{return v;}}return 1;", False),
        ("arm local leak", "match t{E.A=>{let a=1;},E.B=>{return 2;}}return a;", False),
        ("arm break outside loop", "match t{E.A=>{break;},E.B=>{}}return 0;", False),
        ("arm continue outside loop", "match x{some(z)=>{},none=>{continue;}}return 0;", False),
        ("arm assignment to payload", "match x{some(z)=>{z=1;},none=>{}}return 0;", False),
    ]:
        yield title, header+body+"}", valid
    banks = (ROOT / "projects/banks.cw").read_text(encoding="utf-8")
    yield "nested step owners", banks, True
    motion = (SUITE / "motion.cw").read_text(encoding="utf-8")
    yield "step result preserved through refinement", motion.replace("let dy = step", "assert dx > 0; let dy = step"), True
    block = "enum Tag {A, B} struct Block {tag:Tag, xs:[u8?;2]} fn cmp(a:Block,b:Block)->bool {return "
    for title, expr, ok in [
        ("aggregate equality", "a == b", True),
        ("optional inequality", "a.xs != b.xs", True),
        ("optional equality", "a.xs[0] == none(u8)", True),
        ("incompatible array lengths", "a.xs == [none(u8)]", False),
        ("incompatible record and array", "a == b.xs", False),
        ("optional value and payload", "a.xs[0] == 3", False),
        ("aggregate ordering", "a < b", False),
    ]:
        yield title, block+expr+";}", ok
    for title, old, new in [
        ("step in body expression", "return Motion { dx, dy }", "return Motion { dx: result(dx), dy }"),
        ("step result of argument", "result(dx)", "result(p)"),
        ("step result of state cell", "result(dx)", "result(dx.previous)"),
        ("not a step result", "result(dx)", "result(1)"),
        ("hidden stateful call", "step difference(p.x)", "difference(p.x)"),
        ("step in branch", "let dx = step", "if p.x == 0 {let u=step difference(p.y);}let dx=step"),
        ("step after possible exit", "let dx = step", "if p.x == 0 {return Motion {dx:0,dy:0};}let dx=step"),
        ("step in loop", "let dx = step", "for i in 0..2 {let u=step difference(p.y);}let dx=step"),
        ("mutable instance", "let dx = step", "var dx = step"),
        ("duplicate instance", "let dy", "let dx"),
        ("unknown instance", "step difference", "step later"),
        ("not a step", "step difference(p.x)", "step difference(p.x)+1"),
    ]:
        assert old in motion
        yield title, motion.replace(old,new), False
    base = (SUITE / "frames.cw").read_text(encoding="utf-8")
    stream = (SUITE / "stream.cw").read_text(encoding="utf-8")
    signal = (SUITE / "filter.cw").read_text(encoding="utf-8")
    for title, old, new in [
        ("single invocation", "every 1ms", ""),
        ("minimum gap", "every 1ms", "sporadic 2ms"),
        ("microseconds", "every 1ms", "every 1000 us"),
        ("explicit return type", "var total =", "var total: i32 ="),
        ("negative division", "total / N", "total / -4"),
        ("comment bytes", "const N", "// α and # and code-like words\nconst N"),
        ("swapped fields", "low: lo, high: hi", "high: hi, low: lo"),
    ]:
        assert old in base
        yield title, base.replace(old, new), True
    for title, src, old, new in [
        ("deadline beyond period", base, "200us", "1001us"),
        ("zero deadline", base, "200us", "0us"),
        ("two entries", base, "entry summarize", "entry no deadline 1s fallback 1; entry summarize"),
        ("duration overflow", base, "1ms", "5000s"),
        ("duplicate binding", base, "var hi", "var lo"),
        ("write immutable value", base, "var hi", "let hi"),
        ("missing return", base, "return Stats { low: lo, high: hi, mean: total / N };", ""),
        ("missing record field", base, "high: hi,", ""),
        ("duplicate record field", base, "high: hi,", "low: hi,"),
        ("wrong initializer type", base, "const N =", "const N: bool ="),
        ("record tag", base, "fallback Stats", "fallback Spare"),
        ("array bounds", base, "xs[0]", "xs[N]"),
        ("loop span too large", base, "x in xs", "x in 0..xs[0]"),
        ("zero iterations", base, "x in xs", "x in 1..1"),
        ("late declaration", base, "var hi", "state hi"),
        ("return type", base, "mean: Sample", "mean: bool"),
        ("invalid result reference", base, "result.low", "after(lo)"),
        ("missing match arm", stream, "Event.Timeout => Status.Waiting,", ""),
        ("duplicate arm", stream, "Event.Timeout =>", "Event.Restart =>"),
        ("case from other enum", stream, "Event.Restart =>", "Status.Accepted =>"),
        ("integer discriminant", stream, "match event", "match seq"),
        ("cross enum equality", stream, "event != Event.Timeout", "event != Status.Gap"),
        ("invalid enum fallback", stream, "fallback Status.Waiting", "fallback 2"),
        ("enum arithmetic", stream, "seq + 1", "seq + Event.Data"),
        ("mutable state capture", signal, "return acc / 8", "return history[0]"),
        ("function budget", signal, "24 ops", "1 ops"),
        ("direct recursion", signal, "return acc / 8", "return smooth(frame)"),
        ("misplaced state", signal, "state history", "let x2 = 0; state history"),
        ("history size", signal, "[Sample; 4]", "[Sample; 17]"),
        ("call arity", signal, "smooth(history)", "smooth(history,x)"),
        ("clipped result", signal, "acc / 8", "acc / 7"),
    ]:
        assert old in src
        yield title, src.replace(old, new), False
    for title, body, valid in [
        ("entire array", "assert all y in [x,2,3] { y >= 0 }; return x;",True),
        ("existential", "return if any i in 0..4 { x==i } { x } else { -1 };",True),
        ("sum", "return (sum i in -3..2 { x*i })+1;",True),
        ("single boolean", "assert all k in 0..1 { k==0 };return x;",True),
        ("single integer", "return sum i in [3] { i*x };",True),
        ("nested", "return sum i in 0..3 { sum j in [x,i] { j } };",True),
        ("index binding", "let a=[x,0];assert all i in 0..len(a) { a[i]>=0 };return x;",True),
        ("sum overflow", "return sum i in 0..2 { 2147483647 };",False),
        ("bad single sum", "let n=sum i in 0..1 { true };return x;",False),
        ("bad single all", "let n=all i in [x] { i };return x;",False),
        ("empty fold", "return sum i in 0..0 { i };",False),
        ("fold too long", "return sum i in 0..129 { i };",False),
        ("fold shadow", "return sum x in 0..2 { x };",False),
        ("fold escape", "assert any k in 0..4 {x==k}; return k;",False),
        ("bounded fold", "return sum i in 0..x {i};",True),
        ("offset upper bound","return sum i in 1..x + 1 { i };",True),
        ("lower bound from input","return sum i in x..4 { i };",True),
        ("two variable bounds","return sum i in x..3-x { i };",True),
        ("signed lower bound","return sum i in -x..x+1 { i };",True),
        ("bounded universal","return if all i in x..3 {i>=x} {1} else {0};",True),
        ("bounded existential","return if any i in 0..x {i==1} {1} else {0};",True),
        ("update inside range","var n=x;var t=0;for i in 0..n {t+=i;n=0;}return t;",True),
        ("dynamic early return","for i in x..3 {if i!=0 {return i;}}return 0;",True),
        ("two dynamic exits","var v=0;for i in 0..x {if i==0 {continue;}if i==2 {break;}v+=i;}return v;",True),
        ("bounded nested fold","return sum i in 0..x {sum j in 0..i+1 {j}};",True),
        ("maximum bounded span","for i in x..128 {} return x;",True),
        ("bounded literal index","let a=[3,2,1];return sum i in 0..x {a[i]};",True),
        ("Boolean endpoint","for i in 0..(x==1) {}return x;",False),
        ("aggregate start","return sum i in [x]..3 {i};",False),
        ("negative maximum span","for i in 3..x {}return x;",False),
        ("overlong variable span","for i in x..129 {} return x;",False),
        ("wide difference","for i in -2147483648..x {} return x;",False),
        ("one bad selected index","let a=[3,2];return sum i in 0..x {a[i]};",False),
        ("unused partial element","return sum i in 0..x {10/i};",False),
        ("Boolean term on variable span","return sum i in 0..x {true};",False),
        ("integer term on variable span","return if any i in x..3 {i} {0} else {1};",False),
        ("invalid collection", "return sum i in x {i};",False),
        ("sum unreachable code", "return sum i in [x,0] {1/i};",False),
        ("get","let ys = [3,2,1]; return match get(ys,x) { some(y)=>y, none=>0 };",True),
        ("optional argument","let y:u8?=some(x); return match y {none=>1,some(v)=>v};",True),
        ("explicit missing","let y=none([u8;3]); return match y {some(t)=>t[0],none=>0};",True),
        ("nested options","let y:u8??=some(none(u8)); return x;",True),
        ("optional division", "return match checked_div(x,x) {some(q)=>q,none=>1};",True),
        ("wrong payload","let y:u8?=some(true);return x;",False),
        ("inaccessible payload","let y=some(x);return y.payload;",False),
        ("partial optional","return match some(x) {some(t)=>t};",False),
        ("duplicate optional","return match some(x) {none=>1,none=>2};",False),
        ("option of scalar","return match x {some(t)=>t,none=>1};",False),
        ("optional shadowing","return match some(x) {some(x)=>x,none=>1};",False),
        ("undefined on empty","return match some(x) {some(t)=>t,none=>t};",False),
        ("invalid optional shape","let y = [some(x),none(bool)];return x;",False),
        ("invalid checked division","let y = checked_div(true,x);return x;",False),
        ("empty lookup","let y = get(x,x);return x;",False),
        ("optional depth","let y = none(u8???????);return x;",False),
        ("bounded while","var y=x; while y>0 limit 3 {y-=1;} return y;",True),
        ("loop checks inactive arm","var i=0; while i<x limit 4 { assert i < x; i+=1; } return i;",True),
        ("missing loop limit","while x>0 {assert false;} return x;",False),
        ("negative loop limit","while x>0 limit -1 {} return x;",False),
        ("nonconstant limit","while x>0 limit x {} return x;",False),
        ("oversize loop limit","while x>0 limit 129 {} return x;",False),
        ("while needs bool","while x limit 1 {} return x;",False),
        ("guarded early exit", "if x == 0 {return 1;} return x;", True),
        ("dynamic update", "var a = [0; 4]; a[x] = 3; return a[x];", True),
        ("compound update", "var a = [1; 4]; a[x] += x; return a[2];", True),
        ("clamp", "return clamp(x+2,1,3);", True),
        ("signed product", "return (x-2)*(x-1);", True),
        ("safe division", "return (x-2)/(x+1);", True),
        ("dynamic divisor", "return 3/x;", False),
        ("guarded nonzero divisor", "return if x == 0 {1} else {1/x};", True),
        ("zero included", "return if x >= 0 {1/x} else {1};", False),
        ("conjunctive bounds", "let a=[3,8]; return if 0<=x && x<len(a) {a[x]} else {0};", True),
        ("bounds with short circuit", "let a=[3,8]; return if x<len(a) && a[x]>0 {1} else {0};", True),
        ("negated disjunction", "let a=[3,8]; if x<0 || x>=len(a) {return 1;} return a[x];", True),
        ("guard lost to mutation", "var y=x; if y<2 {y=x;return [3,8][y];} return 0;",False),
        ("guard escapes", "let a=[3,8]; if x<len(a) { let j=x; } return a[x];",False),
        ("accepted assertion","assert x>0;return 20/x;", True),
        ("unsigned loop","var y:u8=x;while y>0 limit 3 {y-=1;}return y;",True),
        ("selected arm only","if x==0 {return 1/x;}return 0;",False),
        ("underflow guard","var y:u8=x;if y!=0 {y-=1;}return y;",True),
        ("short circuit alternative","return if x==0 || 9/x>0 {1} else {2};", True),
        ("overflow", "return 2147483647+x;", False),
        ("division overflow", "return -2147483648 / -1;", False),
        ("oversize array", "let a=[x;129]; return a[0];", False),
        ("reversed clamp", "return clamp(x,3,1);", False),
        ("loop return", "for i in 0..4 {return x;} return 0;", True),
        ("loop fallthrough", "for i in 0..4 {return x;}", False),
        ("loop guard with break", "while x==0 limit 1 {break;} return x;", True),
        ("loop guard with continue", "var y=x;while y>0 limit 3 {y-=1;continue;}return y;", True),
        ("loop tail after continue", "for i in 0..2 {continue;return i;}return 0;", False),
        ("break outside loop", "if x==1 {break;}return x;", False),
        ("continue outside loop", "continue;", False),
        ("guarded index after break","for i in [x,0] { if i>=2 {break;} return [1,2][i]; }return 0;",True),
        ("guarded divisor after continue","var t=0; for i in [x,1] { if i==0 {continue;} t+=12/i; }return t;",True),
        ("guarded transfer in else","var t=0; for i in [x,1] { if i>0 {} else {continue;} t+=12/i; }return t;",True),
        ("nested transfers","for i in 0..2 {for j in 0..2 {if x==i {break;} if x==j {return 1;}}}return x;",True),
        ("wrong type at return","for i in 0..2 {if i==x {return true;}} return 0;",False),
        ("two closed arms","for i in 0..2 {if i==x {break;}else{continue;}assert false;}return 0;",False),
        ("skip the other index", "for i in 0..3 {if i==x {continue;} if i==2 {return i;}}return 4;",True),
        ("missing semicolon","while x==0 limit 1 {break}return x;",False),
        ("bad update", "var a = [0; 3]; a[x] = 3; return x;", False),
        ("over budget", "var y=0; for i in 0..128 { y += x + 1; } return y;", False),
        ("local escape", "if x == 1 { let y = x; } return y;", False),
        ("uncallable path", "if true {return x;} else {return x;} return 0;", False),
        ("unreachable expression", "return x; assert false;", False),
        ("forgotten return", "if x > 0 {return 2;}", False),
        ("state in helper", "return sticky(x);", False),
    ]:
        code = f"fn f(x: int[0..=3]) -> i32 {{ {body} }}"
        if title == "state in helper":
            code = "fn sticky(x: u8) -> u8 {state old: u8=0; old=x;return old;} " + code
        yield title, code, valid
    for label, src, ok in [
        ("contextual keywords","fn sum(all:u8,any:u8)->i32 {return all+any;} fn f(x:u8)->i32 {return sum(x,x);}",True),
        ("fold function", "fn g(x:u8)->bool requires {x>0} {return x<5;} fn f(xs:[u8;2])->bool {return true || any x in xs {g(x)};}",True),
        ("sum enum", "enum E {A} fn f()->i32 {return sum i in [E.A] {i};}",False),
        ("guarded index from requirement","fn get_at(i:i16)->u8 requires { i>=0 && i<4 } {return [1,2,3,4][i];}",True),
        ("signed divisor spans zero","fn f(x:i16)->i32 {return if x!=0 {1/x}else{0};}",False),
        ("signed bounds","fn f(x:i16)->i8 {return if -128<=x && x<128 {x}else{0};}",True),
        ("upper endpoint","fn f(x:i32)->i32 {return if x==2147483647 {x}else{x+1};}",True),
        ("lower endpoint","fn f(x:i32)->i32 {return if x==-2147483648 {x}else{x-1};}",True),
        ("lower endpoint bad","fn f(x:i32)->i32 {return if x>=-2147483648 {x-1}else{x};}",False),
        ("constant argument, dead division","fn g(i:u8)->i32 {return if i==0 {0} else {99/i};} fn f(a:u8)->i32 {return g(0);}",True),
        ("specialized argument cannot hide invalid body","fn g(i:u8)->i32 {return 1/i;} fn f(a:u8)->i32 {return g(3);}",False),
        ("signed remainder", "fn f(x:i32)->i32 {return x % 256;}", True),
        ("signed minimum remainder", "fn f(x:i32)->i32 {return x % -2147483648;}", True),
        ("signed negative remainder","fn f(x:i16)->i8 {return x % -128;}",True),
        ("remainder sign", "fn f(x:i16)->u8 {return x % 256;}",False),
        ("variable remainder", "fn f(x:i16,y:int[1..=4])->i32 {return x%y;}",True),
        ("remainder update","fn f(x:u8)->u8 {var a=[x;4];a[2]%=7;return a[2];}",True),
        ("residual zero","fn f(x:u8)->i32 { return 7%x;}",False),
        ("residual negative index","fn f(x:i16)->u8 {return [1,2][x%2];}",False),
        ("residual overflow","fn f(x:i32,y:int[1..=3])->i32 { return x%y;}",False),
        ("short circuit helper","fn g(i:u8)->bool requires {i>0} {return i<5;} fn f(x:u8)->bool {return x==0 || g(x);}",True),
    ]:
        yield label,src,ok


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kit", action="store_true")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    os.chdir(ROOT)
    executable = ROOT / ("" if args.kit else "target/release") / ("clockwing.exe" if os.name == "nt" else "clockwing")
    shipped = {path.stem for path in SUITE.glob("*.cw")}
    reports = []
    subprocess.run(["lake", "build", "Library"], check=True, stdout=subprocess.PIPE, timeout=600)
    with tempfile.TemporaryDirectory() as work:
        paths = []
        for n, (label, source, expected) in enumerate(variants()):
            path = Path(work)/f"{n}.cw"
            path.write_bytes(source.encode())
            paths.append(path)
            native = subprocess.run([executable,"check",path], capture_output=True, timeout=10)
            assert native.returncode == int(not expected), (label, native.stdout[:250], native.stderr[:250])
            counts = re.findall(r"· operations (\d+) ",native.stdout.decode("utf-8"))
            assert not expected or counts, (label, native.stdout[:250])
            result = "accept "+" ".join(counts) if expected else "reject"
            report = dict(case=label, result=result)
            if label in shipped:
                # The entry may precede other definitions. Retain the names
                # corresponding to the checked sequence of operation counts.
                names = re.findall(r"^([^ ]+) · operations ", native.stdout.decode("utf-8"), re.M)
                assert len(names) == len(set(names)) == len(counts), label
                report["definitions"] = names
            reports.append(report)
        # Leave space for long temporary-directory prefixes on Windows.
        decisions = []
        for i in range(0,len(paths),96):
            checked = subprocess.run(["lake","env","lean","--tstack=65536","-j1","--run",
                                      "tools/ReadPrograms.lean",*paths[i:i+96]], check=True,
                                     stdout=subprocess.PIPE, timeout=240)
            decisions.extend(checked.stdout.decode().splitlines())
        for actual, expected in zip(decisions, reports, strict=True):
            assert actual == expected["result"], (expected, actual)
    rejected = sum(x["result"] == "reject" for x in reports)
    print(len(reports), "labelled programs,", rejected,"required rejections. Both readers agree.")
    path = Path("research/results/frontends.json")
    data = {"rejected": rejected,"accepted": len(reports)-rejected,"cases":reports}
    if args.check:
        assert json.loads(path.read_bytes()) == data
    else:
        path.write_bytes((json.dumps(data,indent=2)+"\n").encode())


if __name__ == "__main__":
    main()
