"""Regenerate the timer note's two vector figures from the archived result."""
from collections import Counter
import json
from itertools import product
import figures as f


def checked_data():
    raw = json.loads((f.DATA/"timers.json").read_bytes())
    proof = json.loads((f.DATA/"timed-validation.json").read_bytes())["controllers"]
    assert raw["direct_sha256"] == proof["settle"]["wasm_sha256"]
    assert [proof[k]["slots"] for k in ("settle","warm")] == [43,30]
    for name in proof:
        checks = list(proof[name]["counterexample_queries"].values())
        assert len(checks) == 10 and set(checks) == {"unsat"}
    assert raw["rows"] == sum(raw["status"].values()) == 77407
    assert raw["status"]["Ok"] == 77384
    expected = Counter()
    for a,b,c,d in product(range(11), repeat=4):
        times = (a,1000+b,2000+c,3000+d)
        qualifying = next(t for t in times if t-a>=2000)
        expected[qualifying-a+106] += 1
    assert dict(expected) == {int(k):v for k,v in raw["responses_us"].items()}
    assert sum(expected.values()) == raw["combinations"] == 14641
    assert sum(v for k,v in expected.items() if k<3000)==raw["qualify_third"]==7986
    assert raw["qualify_fourth"]==6655 and raw["witness"]==[1,0,0,10]
    assert expected[max(expected)] == 11 and max(expected)==raw["peak_handoff_us"]==3115
    return expected


def matrix():
    f.setup("timer-offsets",167)
    x,y,s=28,16,11
    f.text(x+5.5*s,156,"Third offset (µs)","mid",f.ink,True)
    f.c.saveState()
    f.c.translate(7,y+5.5*s)
    f.c.rotate(90)
    f.text(0,0,"First offset (µs)","mid",f.ink,True)
    f.c.restoreState()
    for i in range(11):
        f.text(x+(i+.5)*s,y+11*s+3,i,"mid",f.muted)
        f.text(x-4,y+(10-i)*s+2.7,i,"end",f.muted)
        for k in range(11):
            a,b=x+k*s, y+(10-i)*s
            third=k>=i
            f.box(a,b,s-.8,s-.8,f.green if third else "#F9D0B8")
            f.text(a+(s-.8)/2,b+2.4,"3" if third else "4","mid",
                   "#FFFFFF" if third else f.ink,True,7)
    for row,hue,head,detail in [(117,f.green,"Third reading","66 offset pairs"),
                                (82,f.rust,"Fourth reading","55 offset pairs")]:
        f.box(160,row-1,5,10,hue)
        f.text(170,row,head,color=f.ink,bold=True,size=9)
        f.text(170,row-13,detail,color=f.muted)
    f.line(160,54,248,54)
    f.text(160,40,"At equal offsets",bold=True)
    f.text(160,27,"the span is exactly")
    f.text(160,15,"2,000 µs.")
    f.c.save()


def spectrum(counts):
    f.setup("timer-responses",147)
    left,right=26,248
    bottom,top=31,121
    for v in [0,400,800,1200]:
        y=bottom+v*(top-bottom)/1400
        f.line(left,y,right,y)
        f.text(left-4,y-2.5,f"{v:,}","end",f.muted)
    for start,end,a,b,color,label in [(2106,2116,left,103,f.green,"Third · 7,986"),
                                     (3096,3115,116,right,f.rust,"Fourth · 6,655")]:
        size=(b-a)/(end-start+1)
        f.text((a+b)/2,134,label,"mid",color,True,8.5)
        for t in range(start,end+1):
            x=a+(t-start)*size
            h=counts[t]*(top-bottom)/1400
            f.box(x+.3,bottom,size-.6,h,color)
            if t in (start,end,2111,3102,3109):
                f.text(x+size/2,18,f"{t:,}","mid",f.muted,size=7)
    f.line(106,28,110,34,f.muted,.9)
    f.line(110,28,114,34,f.muted,.9)
    f.text(0,134,"Runs",bold=True)
    f.text(133,3,"First observation to handoff (µs)","mid",f.ink,True)
    f.c.save()


if __name__=="__main__":
    data=checked_data()
    matrix()
    spectrum(data)
