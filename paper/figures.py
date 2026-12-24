"""Regenerate the paper's vector figures and measured tables from release data."""
from pathlib import Path
import csv
import json
import math
from bisect import bisect_right
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor

HERE=Path(__file__).resolve().parent
DATA=HERE.parent/"research/results"
FIG=HERE/"figures"
FIG.mkdir(exist_ok=True)
ink="#102F35"
green="#006C62"
mint="#93C7B3"
rust="#C24722"
muted="#4C6666"
grid="#D7E1DC"
pale="#EBF3EF"
paper="#FBF8EF"
summary=json.loads((DATA/"summary.json").read_text())
obs=json.loads((DATA/"desktop/observations.json").read_text())


def setup(name,h,w=252):
    global c
    c=canvas.Canvas(str(FIG/(name+".pdf")), pagesize=(w,h),invariant=True)
    c.setTitle("Clockwing / "+name)
    c.setAuthor("Timur Tasci")


def text(x,y,s,align="left",color=ink,bold=False,size=8):
    c.setFillColor(HexColor(color))
    c.setFont("Helvetica-Bold" if bold else "Helvetica",size)
    {"left":c.drawString,"mid":c.drawCentredString,"end":c.drawRightString}[align](x,y,str(s))


def box(x,y,w,h,fill):
    c.setFillColor(HexColor(fill))
    c.rect(x,y,w,h,stroke=0,fill=1)


def line(x,y,a,b,color=grid,width=.6,dash=None):
    c.setLineWidth(width)
    c.setStrokeColor(HexColor(color))
    c.setDash(dash or [])
    c.line(x,y,a,b)
    c.setDash([])


def dot(x,y,color):
    c.setFillColor(HexColor(color))
    c.circle(x,y,2.4,stroke=0,fill=1)


def intervals():
    setup("window",132)
    x=lambda a: 43 + (a-50)*.65
    for v in range(50,351,50):
        line(x(v),23,x(v),104)
        text(x(v),12,v,"mid",muted)
    text(138,1,"Phase (µs)","mid",muted)
    for y,name,a,b,col in [(93,"Eye",115,331,green),(64,"Axis",105,291,green),(35,"Both",115,291,ink)]:
        text(1,y-2,name,bold=True)
        box(x(a),y-4,x(b)-x(a),8,col)
        text(x(a)-3,y-2,a,"end",col,True)
        text(x(b)+3,y-2,b,"left",col,True)
    line(x(180),25,x(180),111,rust,1.3,[3,2])
    text(x(180),116,"Configured phase 180","mid",rust,True)
    c.save()


def architecture():
    setup("architecture",129,508)
    text(0,116,"OFFLINE",bold=True,color=green)
    text(0,38,"PER SCAN",bold=True,color=green)
    def block(x,y,w,a,b,bg=pale):
        box(x,y,w,34,bg)
        text(x+w/2,y+20,a,"mid",ink,True,8.5)
        text(x+w/2,y+7,b,"mid",muted,False,7.8)
    def arrow(a,y,b):
        line(a,y,b,y,muted,1)
        line(b-4,y+2.5,b,y,muted,1)
        line(b-4,y-2.5,b,y,muted,1)
    for y in [79,0]:
        for x in [110,241,372]:
            arrow(x+3,y+17,x+17)
    block(0,79,110,"Source + host","Types, time and layout")
    block(130,79,111,"Register program","Static range checks")
    block(261,79,111,"Obligations","Functional and temporal")
    block(392,79,115,"Offline checks","Lean, Z3 and exploration")
    block(0,0,110,"Snapshot","Image and generation")
    block(130,0,111,"Bounded execution","Old state and inputs")
    block(261,0,111,"Commit gate","Status, age and tail")
    block(392,0,115,"Logical handoff","Candidate or fallback",paper)
    line(185,79,185,34,rust,1.2)
    line(182,38,185,34,rust,1.2)
    line(188,38,185,34,rust,1.2)
    text(194,54,"Immutable listing and task constants",color=rust,bold=True)
    c.save()


def frontier():
    setup("frontier",151)
    x=lambda v:25+v*1.79
    y=lambda v:25+v*1.39
    for i in [0,20,40,60,70]:
        line(x(0),y(i),x(120),y(i))
        text(20,y(i)-2,i,"end",muted)
    for i in [0,20,40,60,80,100,120]:
        text(x(i),13,i,"mid",muted)
    text(25,139,"Instruction ceiling",color=ink,bold=True)
    text(134,1,"Clock error radius (µs)","mid",muted)
    line(x(0),y(17),x(103),y(17),rust,1,[3,2])
    line(x(103),y(17),x(103),y(0),rust,1,[3,2])
    line(x(0),y(70),x(50),y(70),green,2)
    line(x(50),y(70),x(120),y(0),green,2)
    dot(x(50),y(70),green)
    dot(x(103),y(17),rust)
    text(x(50),y(70)+6,"(50, 70)","mid",green,True)
    text(x(103)-21,y(17)+5,"(103, 17)","end",rust,True)
    text(x(23),y(56),"Deadline","mid",green)
    text(x(94),y(46),"Freshness","mid",green)
    c.save()


def groups():
    setup("grid",135)
    for start,label,col in [(0,"Fixed",ink),(69,"Recovered",green),(157,"No phase","#D4A18A")]:
        box(start,122,8,7,col)
        text(start+12,122,label,bold=True)
    text(0,102,"Age limit (µs)",color=muted)
    text(250,102,"1,560 local passes per row","end",muted)
    for i,age in enumerate([240,360,420,1200]):
        y=82-24*i
        row=summary["fresh"][str(age)]
        text(34,y,age,"end",bold=True)
        x=41
        for key,color in [("fixed",ink),("recovered",green),("no_phase","#D4A18A")]:
            n=row[key]
            width=n*209/1560
            box(x,y-4,width,14,color)
            if width>22:
                text(x+width/2,y,n,"mid",ink if key=="no_phase" else "#FFFFFF",True)
            x+=width
    c.save()


def wake():
    setup("wake",153)
    xs=[]
    for run in range(1,4):
        with (DATA/"desktop"/f"run{run}.csv").open() as f:
            xs.extend(int(r["wake_ns"])/1000 for r in csv.DictReader(f))
    xs.sort()
    assert len(xs)==15000
    x=lambda v:26+(math.log10(v))*50
    y=lambda v:26+v*.99
    for pct in [0,25,50,75,100]:
        line(x(1),y(pct),x(20000),y(pct))
        text(21,y(pct)-2,pct,"end",muted)
    for v in [1,10,100,1000,10000]:
        text(x(v),14,f"{v:,}","mid",muted)
    text(25,141,"Releases above threshold (%)",bold=True)
    text(130,1,"Wake-up delay threshold (µs, log scale)","mid",muted)
    for v in [20,170]:
        line(x(v),y(0),x(v),y(100),rust,1,[3,2])
    text(x(20)-4,y(42),"20","end",rust,True)
    text(x(170)+4,y(88),"170","left",rust,True)
    v=1
    for i in range(1,430):
        u=10**(i/100)
        p=lambda z:100*(len(xs)-bisect_right(xs,z))/len(xs)
        line(x(v),y(p(v)),x(u),y(p(u)),green,1.7)
        v=u
    dot(x(170),y(p(170)),rust)
    text(x(170)+6,y(p(170))+4,"62.0%","left",rust,True)
    c.save()


def lane():
    setup("lane",142)
    x=lambda v: 49+v*.48
    for n in range(0,401,100):
        line(x(n),18,x(n),122)
        text(x(n),7,n,"mid",muted)
    for y,a,b,name,color in [(113,115,291,"Network",green),(85,150,208,"Thermal",muted),
                             (58,330,384,"Filter",muted),(31,208,330,"Update",ink)]:
        text(0,y-3,name,bold=True)
        box(x(a),y-5,x(b)-x(a),10,color)
        text(x(a)-2,y-2,a,"end",color,True)
        if b>360:
            text(x(b)-2,y-2,b,"end","#FFFFFF",True)
        else:
            text(x(b)+2,y-2,b,"left",color,True)
    line(x(208),37,x(208),79,rust,.9,[2,2])
    line(x(330),37,x(330),52,rust,.9,[2,2])
    text(50,130,"Offset in the common time base (µs)",bold=True)
    c.save()


def tables():
    rows=[]
    for i,r in enumerate(obs["runs"]+[obs["pooled"]],1):
        a=r["wake_ns"]
        values=[str(i) if i<4 else "All"]+[f"{a[k]/1000:,.1f}" for k in ("median","p99","maximum")]
        values+=[f"{r[k]:,}" for k in ("beyond_jitter","late")]
        rows.append(" & ".join(values)+r" \\")
    (HERE/"desktop.tex").write_bytes(("\n".join(rows)+"\n").encode())
    data=json.loads((DATA/"differential.json").read_text())
    rows=[]
    for name,counts in data["counts"].items():
        assert sum(counts.values())==data["rows_per_task"]
        fields=[name.title(),str(counts["0"]),str(counts["7"]),str(counts["8"]),
                str(sum(v for k,v in counts.items() if k not in ["0","7","8"]))]
        rows.append(" & ".join(fields)+r" \\")
    (HERE/"scans.tex").write_bytes(("\n".join(rows)+"\n").encode())


if __name__=="__main__":
    intervals()
    architecture()
    frontier()
    groups()
    wake()
    lane()
    tables()
