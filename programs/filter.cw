// Four-tap binomial filter. History belongs to this instance.
type Sample = int[-2047..=2047];
const N = 4;
const weights = [1, 3, 3, 1];

fn smooth(frame: [Sample; N]) -> Sample budget 24 ops {
    var acc = 0;
    for i in 0..N {
        acc += weights[i] * frame[i];
    }
    return acc / 8;
}

fn filter(x: Sample) -> Sample
    ensures { after(history)[0] == x }
    ensures { all i in 1..N { after(history)[i] == history[i - 1] } }
    ensures {
        result == (
            sum i in 0..2 { weights[i] * (after(history)[i] + after(history)[3 - i]) }
        ) / 8
    }
{
    state history: [Sample; 4] = [0; 4];

    for i in 0..3 {
        history[3 - i] = history[2 - i];
    }
    history[0] = x;
    return smooth(history);
}

entry filter every 250us deadline 125us fallback 0;
