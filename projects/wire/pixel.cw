import Wire.words;

fn pixel(frame: [u8; 6]) -> u16 {
    let rgb = words[3](frame);
    let r = rgb[0] / 2048;
    let g = rgb[1] / 1024;
    let b = rgb[2] / 2048;
    return (r * 64 + g) * 32 + b;
}

entry pixel every 500us deadline 150us fallback 0;
