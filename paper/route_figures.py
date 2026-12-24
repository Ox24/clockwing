"""Recreate the figures for the multi-rate technical note and audit the formula."""
from collections import Counter
import csv
import json
import figures as f


def clock_lines():
    f.setup("route-path", 141)
    x = lambda t: 35 + (t+50)*0.0805
    for t in range(0, 2501, 500):
        f.line(x(t), 24, x(t), 126)
        f.text(x(t), 13, f"{t:,}", "mid", f.muted)
    f.text(137, 2, "Nominal time (µs)", "mid", f.muted)
    for name, y in (("Probe", 115), ("Filter", 76), ("Fan", 35)):
        f.line(34, y, 246, y)
        f.text(0, y-2, name, bold=True)
    for t, u, a, b, color, dash in [(540, 950, 115, 76, f.rust, None),
                                     (950, 1700, 76, 76, f.rust, [3, 2]),
                                     (1540, 1700, 115, 76, f.green, None),
                                     (1700, 2410, 76, 35, f.ink, None)]:
        f.line(x(t), a, x(u), b, color, 1.65, dash)
    f.text(x(1325), 64, "previous", "mid", f.rust, True, 7.5)
    for row, y, start, period, count in [("P", 115, 40, 500, 5), ("F", 76, 200, 750, 4), ("A", 35, 410, 1000, 3)]:
        for i in range(count):
            at = x(start + period*i)
            color = {("P", 1): f.rust, ("P", 3): f.green, ("F", 1): f.rust,
                     ("F", 2): f.ink, ("A", 2): f.ink}.get((row, i), f.muted)
            if color == f.muted:
                f.c.setStrokeColor(f.HexColor(color))
                f.c.setLineWidth(.7)
                f.c.setFillColor(f.HexColor("#FFFFFF"))
                f.c.circle(at, y, 2.4, stroke=1, fill=1)
            else:
                f.dot(at, y, color)
            label = at + 4 if row == "F" and i in (1, 2) else at
            f.text(label, y+7, row+str(i), "mid", color, True)
    f.c.save()


def audit():
    saved = json.loads((f.DATA/"route.json").read_bytes())
    # Generate the admitted set directly from the residue box, independent
    # of job enumeration. Verify exact positions, uniqueness and both ages.
    points = {}
    for a in range(124, 197):
        for b in range(134, min(253, 388-a)+1):
            for m in range(3):
                for d in range(2):
                    pair = (40+a+250*m, 40+a+b+500*d)
                    if pair in points:
                        raise ValueError("two tuples label the same phase pair")
                    points[pair] = a+b+1552
    with (f.DATA/"route-sweep.csv").open() as fh:
        reference = {(int(r["middle_us"]), z) for r in csv.DictReader(fh)
                     if r["outcome"] == "admitted"
                     for z in range(int(r["last_start_us"]), int(r["last_end_exclusive_us"]))}
    if set(points) != reference:
        raise ValueError("analytical region differs from the sweep")
    h = Counter(points.values())
    if h != {int(a): n for a, n in saved["history_counts"].items()}:
        raise ValueError("history counts differ")
    if {a-1000: n for a, n in h.items()} != {int(a): n for a, n in saved["admitted_age_counts"].items()}:
        raise ValueError("current age counts differ")
    if sum(n for a, n in h.items() if a <= 1850) != saved["admitted_at_1850"]:
        raise ValueError("tight count differs")
    print("Residue formula reproduces the admitted set and both histograms")
    return points, h


def phase_map(points):
    f.setup("route-map", 187)
    x = lambda z: 32 + z*.21
    y = lambda a: 27 + a*.178
    f.box(x(0), y(0), 210, 133.5, f.pale)
    for value in (0, 250, 500, 750):
        f.line(x(0), y(value), x(1000), y(value), "#C8D6D0", .5)
        f.text(27, y(value)-2, value, "end", f.muted)
    for value in (0, 250, 500, 750, 1000):
        f.line(x(value), y(0), x(value), y(750), "#C8D6D0", .5)
        f.text(x(value), 16, f"{value:,}", "mid", f.muted)
    f.text(137, 3, "Fan phase (µs)", "mid", f.muted)
    f.c.saveState()
    f.c.translate(7, 94)
    f.c.rotate(90)
    f.text(0, 0, "Filter phase (µs)", "mid", f.muted)
    f.c.restoreState()
    for cut, colour in [(1940, f.mint), (1850, f.green)]:
        # Each contiguous run is one vector rectangle. Render all runs
        # of the same colour in one fill so there are no internal seams.
        path = f.c.beginPath()
        for a in range(750):
            for d in (0, 500):
                xs = [z for z in range(d+290, d+430) if points.get((a, z), 9999) <= cut]
                if xs:
                    if xs[-1] - xs[0] + 1 != len(xs):
                        raise ValueError("non-contiguous run")
                    path.rect(x(xs[0]), y(a), len(xs)*.21, .178)
        f.c.setFillColor(f.HexColor(colour))
        f.c.drawPath(path, fill=1, stroke=0)
    for a, z, label, y1 in [(200, 410, "Reference", 78), (164, 298, "Minimum", 41)]:
        f.dot(x(z), y(a), f.rust)
        tx = x(z)+11 if z == 410 else x(z)-13
        f.line(x(z), y(a), tx, y1, f.rust, .65)
        f.text(tx, y1+2 if z == 410 else y1-8, label, "mid", f.rust, True, 7)
    for pos, fill, legend in [(30, f.green, "Fits 1,850 µs"), (120, f.mint, "Fits 1,940 µs only")]:
        f.box(pos, 174, 8, 8, fill)
        f.text(pos+12, 175, legend, color=f.ink, bold=True)
    f.c.save()


def curve(h):
    f.setup("route-counts", 134)
    x = lambda a: 33+(a-1800)*(203/140)
    y = lambda count: 25+count*.0022
    for cnt in (0, 10000, 20000, 30000, 40000):
        f.line(33, y(cnt), 238, y(cnt))
        f.text(30, y(cnt)-2, f"{cnt:,}", "end", f.muted, size=7.6)
    for tick in (1800, 1850, 1900, 1940):
        f.text(x(tick), 13, f"{tick:,}", "mid", f.muted)
    f.text(134, 1, "History limit (µs)", "mid", f.muted)
    f.text(33, 124, "Admitted phase pairs", bold=True)
    running = 0
    for a in range(1801, 1941):
        next_count = running + h[a]
        f.line(x(a-1), y(running), x(a), y(running), f.green, 1.4)
        f.line(x(a), y(running), x(a), y(next_count), f.green, 1.4)
        running = next_count
        if a in (1850, 1940):
            f.line(x(a), y(0), x(a), y(running), f.rust, .7, [2,2])
            f.dot(x(a), y(running), f.rust)
            f.text(x(a)-4, y(running)+6, f"{running:,}", "end", f.rust, True)
    f.c.save()


if __name__ == "__main__":
    pts, hist = audit()
    clock_lines()
    phase_map(pts)
    curve(hist)
