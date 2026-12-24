// A descriptor is a byte count. Zero ends this batch, 255 is a vacant slot.
type Total = int[0..=1016];

fn pending(sizes: [u8; 4]) -> Total
    ensures {
        result == sum i in 0..4 {
            if sizes[i] != 255 && all j in 0..4 { j >= i || sizes[j] != 0 } {
                sizes[i]
            } else {
                0
            }
        }
    }
{
    var total = 0;
    for size in sizes {
        if size == 0 { break; }
        if size == 255 { continue; }
        total += size;
    }
    return total;
}

entry pending sporadic 2ms deadline 400us fallback 0;
