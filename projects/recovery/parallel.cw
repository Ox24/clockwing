fn retain(x: u8) -> u8
    ensures { result == prev }
    ensures { after(prev) == x }
{
    state prev: u8 = 7;

    let answer = prev;
    prev = x;
    return answer;
}

fn delay(x: u8, inner: bool) -> [u8; 2] {
    state saved: u8 = 3;

    let own = saved;
    saved = x;
    let child = step retain(x) restart if inner;
    return [own, child];
}

fn parallel(a: u8, b: u8, left: bool, inner: bool) -> [u8; 4] {
    let l = step delay(a, inner) restart if left;
    let r = step delay(b, false);
    return [l[0], l[1], r[0], r[1]];
}

entry parallel every 1ms deadline 250us fallback [0; 4];
