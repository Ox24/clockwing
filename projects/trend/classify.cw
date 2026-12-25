type Delta = int[-255..=255];
enum Trend { Unknown, Stable, Falling, Rising }

fn classify(delta: Delta) -> Trend history 0
    ensures { (result == Trend.Rising) == (delta > 12) }
    ensures { (result == Trend.Falling) == (delta < -12) }
    ensures { (result == Trend.Stable) == (delta >= -12 && delta <= 12) }
{
    if delta < -12 { return Trend.Falling; }
    if delta > 12 { return Trend.Rising; }
    return Trend.Stable;
}

entry classify every 1ms deadline 150us fresh 978us fallback Trend.Unknown;
