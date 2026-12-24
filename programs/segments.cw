// Locate one span in a buffer described by item lengths.
const ITEMS = 4;
const LIMIT = ITEMS * 255;
type Position = int[0..=LIMIT];
struct Span { start: Position, stop: Position }

fn offsets[N in 1..=ITEMS](sizes: [u8; N]) -> [int[0..=255 * N]; N + 1] budget 4 + 6 * N ops
    ensures { result[0] == 0 }
    ensures { all i in 0..N { result[i + 1] - result[i] == sizes[i] } }
{
    var out = [0; N + 1];
    for i in 0..N {
        out[i + 1] = out[i] + sizes[i];
    }
    return out;
}

fn segment[N in 1..=ITEMS](sizes: [u8; N], index: int[0..=N - 1], available: Position) -> Span?
    ensures {
        match result {
            none => sum x in sizes { x } > available,
            some(s) => sum x in sizes { x } <= available &&
                s.start == sum i in 0..N { if i < index { sizes[i] } else { 0 } } &&
                s.stop == s.start + sizes[index] && s.stop <= available,
        }
    }
{
    let bounds = offsets[N](sizes);
    if bounds[N] > available { return none(Span); }
    return some(Span { start: bounds[index], stop: bounds[index + 1] });
}

entry segment[ITEMS] sporadic 2ms deadline 300us fallback none(Span);
