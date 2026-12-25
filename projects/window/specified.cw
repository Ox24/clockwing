fn push(bit: bool) -> bool
    ensures { result == (older && recent && bit) }
    ensures { after(older) == recent }
    ensures { after(recent) == bit }
{
    state older: bool = false;
    state recent: bool = false;

    let hit = older && recent && bit;
    older = recent;
    recent = bit;
    return hit;
}

entry push sporadic 5ms deadline 200us fallback false;
