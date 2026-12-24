// Four samples arrive in a single buffer. The same function is callable alone.
type Sample = int[-4095..=4095];
const N = 4;
struct Stats {
    low: Sample,
    high: Sample,
    mean: Sample,
}

fn summarize(xs: [Sample; N]) -> Stats
    ensures { result.low <= result.high }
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
