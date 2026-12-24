// Ordinary computations. These functions have no release policy or I/O mapping.
struct Point { x: i16, y: i16 }

fn taxi(a: Point, b: Point) -> int[0..=131070]
    ensures { result >= 0 }
{
    return abs(a.x - b.x) + abs(a.y - b.y);
}

fn nearest(origin: Point, a: Point, b: Point) -> Point {
    return if taxi(origin, a) <= taxi(origin, b) { a } else { b };
}
