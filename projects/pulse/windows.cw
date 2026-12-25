shared fn power(i: i8, q: i8) -> int[0..=32768] {
    let p = i * i + q * q;
    assert p >= 0;
    return p;
}

fn windows(xs: [i8; 15], ys: [i8; 15]) -> [int[0..=262144]; 8] {
    return map k in 0..8 { sum j in k..(k + 8) { power(xs[j], ys[j]) } };
}

entry windows every 1ms deadline 526us fallback [0; 8];
