fn advance(origin: u8) -> u16
    ensures { result == origin + 128 }
{
    return fold i in 0..128 with position: u16 = origin { position + 1 };
}

entry advance deadline 300us fallback 0;
