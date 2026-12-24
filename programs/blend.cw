// Blend two rows with an 8-bit coverage factor. No persistent state or timer.
type Row = [u8; 4];

fn mix(a: u8, b: u8, alpha: u8) -> u8 {
    let v = (a * alpha + b * (255 - alpha) + 127) / 255;
    return min(v, 255);
}

fn blend(a: Row, b: Row, alpha: u8) -> Row {
    var out = [0; 4];
    for i in 0..4 {
        out[i] = mix(a[i], b[i], alpha);
    }
    return out;
}

entry blend every 2ms deadline 300us fallback [0; 4];
