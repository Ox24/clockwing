enum Token { Idle, More, Done(u16), Overlong, Overflow, Fault }
type Digit = int[0..=127];

fn collect(byte: u8) -> Token {
    state used: int[0..=2] = 0;
    state low: Digit = 0;
    state mid: Digit = 0;

    if used == 0 {
        if byte < 128 { return Token.Done(byte); }
        low = byte - 128;
        used = 1;
        return Token.More;
    }
    if byte == 0 { return Token.Overlong; }
    if used == 1 {
        if byte < 128 { return Token.Done(low + 128 * byte); }
        mid = byte - 128;
        used = 2;
        return Token.More;
    }
    if byte > 3 { return Token.Overflow; }
    return Token.Done(low + 128 * mid + 16384 * byte);
}

fn decode(byte: u8, first: bool) -> Token
    ensures { (result == Token.Idle) == !(open || first) }
    ensures { after(open) == (result == Token.More) }
{
    state open: bool = false;

    let token = step collect(byte) restart if first;
    let active = open || first;
    open = active && token == Token.More;
    return if active { token } else { Token.Idle };
}

entry decode sporadic 500us deadline 300us fallback Token.Fault;
