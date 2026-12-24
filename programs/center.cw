// The same two functions accept four buffer lengths.
type Residual = int[-65535..=65535];

fn mean[N in 1..=4](xs: [i16; N]) -> i16
    ensures { result == (sum x in xs { x }) / N }
{
    var total = 0;
    for x in xs { total += x; }
    return total / N;
}

fn center[N in 1..=4](xs: [i16; N]) -> [Residual; N]
    ensures { all i in 0..N { result[i] - result[0] == xs[i] - xs[0] } }
    ensures { sum x in result { x } == (sum x in xs { x }) % N }
{
    let bias = mean[N](xs);
    var out = [0; N];
    for i in 0..N {
        out[i] = xs[i] - bias;
    }
    return out;
}

entry center[4] every 1ms deadline 200us fallback [0; 4];
