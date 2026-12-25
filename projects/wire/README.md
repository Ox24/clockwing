# A display pixel and a wrapping counter

[Try both projects](https://ox24.github.io/clockwing/proofs.html) · [Verification rules](../../docs/reuse.md) · [Source theorems](Meaning.lean.inc)

The [decoder](wire.cw) reads unsigned little-endian words from a byte array. A fixed-size family handles one, two or three words. The two manifests include this module first, then the application that calls it.

## Display conversion

```clockwing
import Wire.words;

fn pixel(frame: [u8; 6]) -> u16 {
    let rgb = words[3](frame);
    let r = rgb[0] / 2048;
    let g = rgb[1] / 1024;
    let b = rgb[2] / 2048;
    return (r * 64 + g) * 32 + b;
}

entry pixel every 500us deadline 150us fallback 0;
```

The [`pixel` theorem](Meaning.lean.inc) proves that extracting the three fields of the result recovers the top five red bits, top six green bits and top five blue bits of the original 16-bit channels. For example, `pixel([255, 255, 0, 0, 0, 0])` returns 63,488. [Edit the function](https://ox24.github.io/clockwing/editor.html?example=pixel).

## Measuring a counter difference

```clockwing
import Wire.words;

fn elapsed(frame: [u8; 4]) -> u16 {
    let ticks = words[2](frame);
    let delta = ticks[1] - ticks[0];
    if delta < 0 { return 65536 + delta; }
    return delta;
}

entry elapsed sporadic 2ms deadline 120us fallback 0;
```

The [`elapsed` theorem](Meaning.lean.inc) proves that the result equals the second reading minus the first, modulo 65,536. The readings 65,534 and 2 give 4. To interpret this as the actual elapsed tick count, establish separately that fewer than 65,536 ticks passed and the counter did not reset. [Edit the function](https://ox24.github.io/clockwing/editor.html?example=elapsed).

## Reproduce the checks

Run these commands from the kit root with its executable on the path. Use only simulated I/O. The full test also checks the two application theorems against the actual source bytes and verifies the two WebAssembly files independently.

```sh
clockwing test projects/wire/pixel.cwp projects/wire/pixel.cwt
clockwing test projects/wire/elapsed.cwp projects/wire/elapsed.cwt
clockwing simulate projects/wire/pixel.cwp profiles/local.host projects/wire/pixel.cwr
clockwing simulate projects/wire/elapsed.cwp profiles/local.host projects/wire/elapsed.cwr
clockwing verify projects/wire/pixel.cwp --with projects/wire/elapsed.cwp
python tools/test_group.py --kit --full
```

The third call in each replay deliberately exceeds the assumed execution time. The runtime reports `Late` and returns zero. This demonstrates detection and fallback. The late result still misses the deadline. The [host model](../../profiles/local.host) allows 134 µs for the display code and 106 µs for the counter code under its assumptions. The entry deadlines are 150 µs and 120 µs.
