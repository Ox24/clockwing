fn maximum(xs: [i16; 4]) -> i16
    ensures { all x in xs { x <= result } }
    ensures { any x in xs { x == result } }
{
    var best = xs[0];
    for x in xs {
        if x > best { best = x; }
    }
    return best;
}

entry maximum deadline 120us fallback 0;
