// Write an unsigned base-128 integer to a fixed-size buffer.
struct Encoded { bytes: [u8; 3], used: int[1..=3] }

fn encode(value: u16) -> Encoded
    ensures { (result.used == 1) == (value < 128) }
    ensures { (result.used == 3) == (value >= 16384) }
    ensures {
        result.bytes[0] + 128 * result.bytes[1] + 16384 * result.bytes[2]
          == value + if result.used == 1 { 0 } else {
              if result.used == 2 { 128 } else { 16512 }
          }
    }
{
    var n = value;
    var at = 0;
    var bytes = [0; 3];
    while n >= 128 limit 2 {
        let high = n / 128;
        bytes[at] = clamp(n - high * 128 + 128, 128, 255);
        n = high;
        at += 1;
    }
    bytes[at] = min(n, 127);
    return Encoded { bytes, used: at + 1 };
}

entry encode deadline 300us fallback Encoded { bytes: [0; 3], used: 1 };
