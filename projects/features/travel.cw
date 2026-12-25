module Travel {
    fn normalize(x: i8) -> u8 {
        return x + 128;
    }

    export fn measure[N in 2..=4](xs: [i8; N]) -> u16
        ensures { result == sum i in 1..N { abs(xs[i] - xs[i - 1]) } }
    {
        let u = map x in xs { normalize(x) };
        return sum i in 1..N { abs(u[i] - u[i - 1]) };
    }
}
