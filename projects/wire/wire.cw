module Wire {
    fn word(lo: u8, hi: u8) -> u16
        ensures { result == hi * 256 + lo }
    {
        return lo + 256 * hi;
    }

    export fn words[N in 1..=3](frame: [u8; 2 * N]) -> [u16; N]
        ensures { all i in 0..N { result[i] == 256 * frame[2 * i + 1] + frame[2 * i] } }
    {
        return map i in 0..N { word(frame[2 * i], frame[2 * i + 1]) };
    }
}
