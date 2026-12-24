// Running totals for a variable number of signed increments.
type Count = int[0..=4];
type Increments = [i16; 4];
type Totals = [i32; 4];

fn prefix(xs: Increments, count: Count) -> Totals
    ensures { all i in 0..count { result[i] == sum j in 0..i + 1 { xs[j] } } }
    ensures { all i in count..len(xs) { result[i] == 0 } }
{
    var total = 0;
    var out = [0; 4];
    for i in 0..count {
        total += xs[i];
        out[i] = total;
    }
    return out;
}

entry prefix deadline 200us fallback [0; 4];
