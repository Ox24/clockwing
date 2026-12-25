type Delta = int[-255..=255];

fn difference(sample: u8) -> Delta history 1
    ensures { result == sample - previous }
    ensures { after(previous) == sample }
{
    state previous: u8 = 0;

    let delta = sample - previous;
    previous = sample;
    return delta;
}

entry difference every 750us deadline 120us fresh 500us fallback 0;
