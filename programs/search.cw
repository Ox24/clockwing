// Return the first matching position, including position zero.
type Code = int[0..=7];
type Index = int[0..=3];

fn find(xs: [Code; 4], key: Code) -> Index?
    ensures {
        match result {
            some(i) => xs[i] == key && all j in 0..4 { j >= i || xs[j] != key },
            none => all x in xs { x != key },
        }
    }
{
    for i in 0..len(xs) {
        if xs[i] == key { return some(i); }
    }
    return none(Index);
}

entry find deadline 250us fallback none(Index);
