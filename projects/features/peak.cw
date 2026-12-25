module Peak {
    fn normalize(x: i8) -> u8 {
        return abs(x);
    }

    export fn measure[N in 2..=4](xs: [i8; N]) -> u8
        ensures { all x in xs { abs(x) <= result } }
        ensures { any x in xs { abs(x) == result } }
    {
        var largest = normalize(xs[0]);
        for i in 1..N { largest = max(largest, normalize(xs[i])); }
        return largest;
    }
}
