type Delta = int[-255..=255];
enum Status { Missing, Start, First, Next, Gap, Duplicate, Stale, Ambiguous, Hold, Fault }
struct Reading { status: Status, change: Delta? }

fn classify(present: bool, start: bool, seq: u8, held: bool, seen: bool, last: u8) -> Status {
    if !present { return Status.Missing; }
    if start { return Status.Start; }
    if held { return Status.Hold; }
    if !seen { return Status.First; }
    let distance = (256 + seq - last) % 256;
    if distance == 0 { return Status.Duplicate; }
    if distance == 1 { return Status.Next; }
    if distance < 128 { return Status.Gap; }
    if distance == 128 { return Status.Ambiguous; }
    return Status.Stale;
}

fn difference(accept: bool, sample: u8) -> Delta? history 1
    ensures { after(previous) == if accept { some(sample) } else { none(u8) } }
{
    state previous: u8? = none(u8);

    let saved = previous;
    previous = if accept { some(sample) } else { none(u8) };
    if !accept { return none(Delta); }
    return match saved {
        some(old) => some(sample - old),
        none => none(Delta),
    };
}

fn receive(present: bool, start: bool, seq: u8, sample: u8) -> Reading
    ensures { result.status == Status.Next || result.change == none(Delta) }
{
    state held: bool = false;
    state seen: bool = false;
    state last: u8 = 0;
    invariant { !held || seen }

    let status = classify(present, start, seq, held, seen, last);
    let accept = status == Status.Start || status == Status.First ||
        status == Status.Next || status == Status.Gap;
    let dx = step difference(accept, sample) restart if status != Status.Next;
    if accept {
        held = false;
        seen = true;
        last = seq;
    }
    if status == Status.Ambiguous { held = true; }
    return Reading { status, change: dx };
}

entry receive every 1ms deadline 350us
    fallback Reading { status: Status.Fault, change: none(Delta) };
