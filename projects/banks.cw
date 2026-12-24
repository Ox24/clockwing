// Four samples of history in two independent delay lines. Seeds
// distinguish initialization of the first and second delays.
fn latch(x: u8) -> u8
    ensures { result == last }
    ensures { after(last) == x }
{
    state last: u8 = 3;

    let before = last;
    last = x;
    return before;
}

fn pair(x: u8) -> [u8; 2]
    ensures { result == [result(a), result(b)] }
{
    state held: u8 = 9;

    let a = step latch(x);
    let b = step latch(held);
    held = x;
    return [a, b];
}

fn banks(x: u8, y: u8) -> [[u8; 2]; 2]
    ensures { after(other) == y }
    ensures { result == [result(left), result(right)] }
{
    state other: u8 = 4;

    let left = step pair(x);
    let right = step pair(y);
    other = y;
    return [left, right];
}

entry banks deadline 1ms fallback [[0; 2]; 2];
