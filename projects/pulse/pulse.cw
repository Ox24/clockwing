module Frames {
    shared fn power(i: i8, q: i8) -> int[0..=32768] {
        let p = i * i + q * q;
        assert p >= 0;
        return p;
    }

    export fn energy(xs: [i8; 4], ys: [i8; 4]) -> int[0..=131072] {
        return sum k in 0..4 { power(xs[k], ys[k]) };
    }

    export fn peak(xs: [i8; 4], ys: [i8; 4]) -> int[0..=32768] {
        var largest = 0;
        for k in 0..4 { largest = max(largest, power(xs[k], ys[k])); }
        return largest;
    }
}

import Frames.energy;
import Frames.peak;

struct Pulse { energy: int[0..=131072], peak: int[0..=32768], burst: bool }

fn detect(xs: [i8; 4], ys: [i8; 4]) -> Pulse
    ensures { result.burst == (2 * result.peak > result.energy) }
{
    let e = energy(xs, ys);
    let p = peak(xs, ys);
    return Pulse { energy: e, peak: p, burst: 2 * p > e };
}

entry detect every 500us deadline 146us fallback Pulse { energy: 0, peak: 0, burst: false };
