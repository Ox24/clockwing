// Reading a missing channel and dividing invalid operands are recoverable.
fn quotient(total: i32, scale: i32) -> i32?
    ensures {
        match result {
            some(value) => scale != 0 && !(total == -2147483648 && scale == -1),
            none => scale == 0 || (total == -2147483648 && scale == -1),
        }
    }
{
    return checked_div(total, scale);
}

fn channel(index: i16, values: [i32; 4], scale: i32) -> i32?
    ensures {
        match result {
            some(v) => index >= 0 && index < len(values) && scale != 0,
            none => true,
        }
    }
{
    return match get(values, index) {
        some(x) => quotient(x, scale),
        none => none(i32),
    };
}

entry channel deadline 300us fallback none(i32);
