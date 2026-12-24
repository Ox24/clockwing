// Four samples arrive in a single buffer. The same function is callable alone.
type Sample = int[-4095..=4095];
const N = 4;
struct Stats {
    low: Sample,
    high: Sample,
    mean: Sample,
}

fn summarize(xs: [Sample; N]) -> Stats
    ensures { all x in xs { result.low <= x && x <= result.high } }
    ensures { any x in xs { result.low == x } }
    ensures { any x in xs { result.high == x } }
    ensures { result.mean == (sum x in xs { x }) / N }
    ensures { result.low <= result.mean && result.mean <= result.high }
{
    var lo = xs[0];
    var hi = xs[0];
    var total = 0;
    for x in xs {
        lo = min(lo, x);
        hi = max(hi, x);
        total += x;
    }
    return Stats { low: lo, high: hi, mean: total / N };
}

entry summarize every 1ms deadline 200us fallback Stats { low: 0, high: 0, mean: 0 };
