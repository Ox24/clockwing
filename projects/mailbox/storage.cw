// Move each live element forward by one slot in bounded time.
fn drop_first(xs: Slots) -> Slots
    ensures { result[0] == xs[1] && result[1] == xs[2] }
    ensures { result[2] == xs[3] && result[3] == 0 }
{
    var out = [0; CAPACITY];
    for i in 1..CAPACITY {
        out[i - 1] = xs[i];
    }
    return out;
}
