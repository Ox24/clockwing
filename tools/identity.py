"""Original vector artwork. Generates the SVGs with no fonts or external assets."""
from pathlib import Path

OUT=Path("brand")
INK="#102f35"
TEAL="#00766c"
PAPER="#fbf8ef"
ACCENT="#f05a2a"


def mark(ink,wing,tick):
    return f"""<path fill="{wing}" d="M75 41C64 26 33 11 5 7c16 10 29 21 41 36l18 3Z"/>
<path fill="{ink}" d="M4 35l32 7 28-5c8-1 13-2 19 5l10 3-11 2c-5 7-10 10-19 10l-28-5-32 9 20-14Z"/>
<path fill="{wing}" d="M69 45Q45 57 19 87c30-10 50-25 55-39Z"/>
<path fill="{tick}" d="M95 30h5v31h-5zM72 48l11-2-8 7Z"/>"""


def word(ink):
    # A bespoke geometric lower-case wordmark. The 'g' follows the trajectory
    # of the low wing. All coordinates are local to the type.
    return f"""<g stroke="{ink}" fill="none" stroke-width="8" stroke-linecap="round" stroke-linejoin="round">
<path d="M46 15a24 24 0 1 0 0 34M61 5v44q0 7 6 7"/>
<circle cx="92" cy="38" r="18"/>
<path d="M149 24a18 18 0 1 0 0 28M163 5v51m0-16 23-19m-15 13 17 22M198 21l11 35 12-32 12 32 11-35M257 21v35M274 21v35m0-20a15 15 0 0 1 30 0v20"/>
<circle cx="334" cy="38" r="18"/>
<path d="M352 21v37c0 17-17 23-31 13"/>
</g><circle cx="257" cy="7" r="5" fill="{ACCENT}"/>"""


def svg(w,h,inner,title):
    return f'<svg xmlns="http://www.w3.org/2000/svg" width="{w}" height="{h}" viewBox="0 0 {w} {h}" role="img"><title>{title}</title>\n{inner}\n</svg>\n'


def save(name,w,h,body):
    (OUT/(name+".svg")).write_bytes(svg(w,h,body,"Clockwing").encode())


for dark in [False,True]:
    suffix="-dark" if dark else ""
    ink,wing,bg=(PAPER,"#5bd5bd",INK) if dark else (INK,TEAL,PAPER)
    bird=mark(ink,wing,ACCENT)
    logo=f'<g transform="translate(0 1)">{bird}</g><g transform="translate(118 10)">{word(ink)}</g>'
    save("mark"+suffix,104,94,bird)
    save("clockwing"+suffix,482,96,logo)
    steps="".join(f'<path d="M{x} 0v{26 if x%80==0 else 10}"/>' for x in range(0,1041,20))
    banner=f"""<rect width="1120" height="254" rx="8" fill="{bg}"/>
<g transform="translate(44 34) scale(1.48)">{logo}</g>
<g transform="translate(40 209)" stroke="{wing}" stroke-width="2" opacity=".52">{steps}</g>
<path d="M807 118h44V78h52v40h51V78h52v40h67" stroke="{wing}" stroke-width="5" fill="none"/>
<path d="M980 41v137" stroke="{ACCENT}" stroke-width="6"/><circle cx="980" cy="78" r="11" fill="{ACCENT}"/>"""
    save("banner"+suffix,1120,254,banner)
save("icon",112,112,f'<rect width="112" height="112" rx="23" fill="{INK}"/><g transform="translate(4 9)">{mark(PAPER,"#53d4bd",ACCENT)}</g>')
save("mono",104,94,mark(INK,INK,INK))
