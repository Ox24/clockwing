fn rails(bit: bool) -> bool
    ensures { result }
{
    state positive: bool = false;
    state negative: bool = true;
    invariant { positive != negative }

    let valid = positive != negative;
    positive = bit;
    negative = !bit;
    return valid;
}

entry rails sporadic 5ms deadline 200us fallback false;
