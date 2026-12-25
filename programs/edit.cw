// Compare two sequences of three symbols using a single dynamic programming row.
type Word = [u8; 3];

fn edit(a: Word, b: Word) -> int[0..=3]
    ensures { (result == 0) == (a == b) }
    ensures { result <= sum k in 0..3 { if a[k] == b[k] { 0 } else { 1 } } }
{
    var distance = map k in 0..4 { k };
    for i in 0..3 {
        var northwest = distance[0];
        distance[0] = i + 1;
        for j in 0..3 {
            let cost = if a[i] == b[j] { 0 } else { 1 };
            let north = distance[j + 1];
            let west = distance[j];
            distance[j + 1] = min(northwest + cost, 1 + min(north, west));
            northwest = north;
        }
    }
    return distance[3];
}

entry edit deadline 250us fallback 3;
