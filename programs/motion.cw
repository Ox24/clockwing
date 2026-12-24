struct Point { x: i16, y: i16 }
type Delta = int[-65535..=65535];
struct Motion { dx: Delta, dy: Delta }

fn difference(sample: i16) -> Delta
    ensures { result == sample - previous }
    ensures { after(previous) == sample }
{
    state previous: i16 = 0;

    let delta = sample - previous;
    previous = sample;
    return delta;
}

// Each name owns one history. Both updates commit together.
fn motion(p: Point) -> Motion
    ensures { result == Motion { dx: result(dx), dy: result(dy) } }
{
    let dx = step difference(p.x);
    let dy = step difference(p.y);
    return Motion { dx, dy };
}

entry motion every 1ms deadline 150us fallback Motion { dx: 0, dy: 0 };
