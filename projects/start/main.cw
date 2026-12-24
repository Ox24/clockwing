// The return value is the distance between two signed integers.
fn distance(a: i16, b: i16) -> u16
    ensures { result >= a - b }
    ensures { result >= b - a }
    ensures { result == a - b || result == b - a }
{
    return abs(a - b);
}
