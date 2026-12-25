// A delay line of length N. Each call returns the value from N calls ago.
// Missing samples at startup and after reset read as zero.
fn delay[N in 1..=8](byte: u8) -> u8 history N
    ensures { result == samples[N - 1] }
    ensures { after(samples)[0] == byte }
    ensures { all i in 0..N { i == 0 || after(samples)[i] == samples[max(0, i - 1)] } }
{
    state samples: [u8; N] = [0; N];

    var carry = byte;
    for i in 0..N {
        let saved = samples[i];
        samples[i] = carry;
        carry = saved;
    }
    return carry;
}

entry delay[3] every 1ms deadline 150us fallback 0;
