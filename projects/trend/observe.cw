// The link transports one unsigned reading per generation.
fn observe(bytes: u8) -> u8 history 0
    ensures { result == bytes }
{
    return bytes;
}

entry observe every 500us deadline 80us fresh 80us fallback 0;
