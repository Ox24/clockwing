// Cache a running total while keeping the newest sample in slot zero.
fn rolling[N in 2..=4](sample: u8) -> int[0..=(255 * N)]
    ensures { result == sample + sum i in 0..(N - 1) { samples[i] } }
    ensures { after(total) == result }
    ensures { after(samples)[0] == sample }
    ensures { all i in 1..N { after(samples)[i] == samples[i - 1] } }
{
    state samples: [u8; N] = [0; N];
    state total: int[0..=(255 * N)] = 0;
    invariant { total == sum i in 0..N { samples[i] } }

    let updated = total - samples[N - 1] + sample;
    let capacity = 255 * N;
    assert updated >= 0 && updated <= capacity;
    total = updated;
    for i in 1..N {
        samples[N - i] = samples[N - i - 1];
    }
    samples[0] = sample;
    return total;
}

entry rolling[4] every 500us deadline 126us fallback 0;
