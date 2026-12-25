type Delta = int[-255..=255];
enum Trend { Unknown, Stable, Falling, Rising }

fn change(sample: u8) -> Delta? history 1
    ensures { after(previous) == some(sample) }
    ensures {
        result == match previous {
            none => none(Delta),
            some(old) => some(sample - old),
        }
    }
{
    state previous: u8? = none(u8);
    let saved = previous;
    previous = some(sample);
    return match saved {
        some(old) => some(sample - old),
        none => none(Delta),
    };
}

fn classify(delta: Delta?) -> Trend history 0
    ensures { (result == Trend.Unknown) == (delta == none(Delta)) }
{
    match delta {
        none => { return Trend.Unknown; },
        some(x) => {
            if x < -12 { return Trend.Falling; }
            if x > 12 { return Trend.Rising; }
            return Trend.Stable;
        },
    }
}

fn trend(sample: u8) -> Trend history 1
    ensures { result == classify(result(dx)) }
{
    let dx = step change(sample);
    return classify(dx);
}

entry trend every 1ms deadline 250us fallback Trend.Unknown;
