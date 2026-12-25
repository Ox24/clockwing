type Count = int[0..=4];
type Index = int[0..=3];
struct Pick { at: Index, cost: i8 }

fn cheapest(costs: [i8; 4], count: Count) -> Pick?
    ensures {
        match result {
            none => count == 0,
            some(p) => p.at < count && costs[p.at] == p.cost &&
                all i in 0..count { costs[i] >= p.cost && (i >= p.at || costs[i] > p.cost) },
        }
    }
{
    return fold i in 0..count with best: Pick? = none(Pick) {
        match best {
            none => some(Pick { at: i, cost: costs[i] }),
            some(p) => if costs[i] < p.cost {
                some(Pick { at: i, cost: costs[i] })
            } else {
                best
            },
        }
    };
}

entry cheapest every 1ms deadline 276us fallback none(Pick);
