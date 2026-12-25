import Wire.words;

fn elapsed(frame: [u8; 4]) -> u16 {
    let ticks = words[2](frame);
    let delta = ticks[1] - ticks[0];
    if delta < 0 { return 65536 + delta; }
    return delta;
}

entry elapsed sporadic 2ms deadline 120us fallback 0;
