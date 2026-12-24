// A single owner serializes requests. No locks, blocking or heap.
fn mailbox(op: Action, value: u8) -> Reply
    ensures { result.size == after(used) }
    ensures { (result.status == Outcome.Full) == (op == Action.Send && used == CAPACITY) }
    ensures { (result.status == Outcome.Empty) == (op == Action.Take && used == 0) }
    ensures { match result.data {
        some(x) => op == Action.Take && used > 0 && x == items[0],
        none => op != Action.Take || used == 0,
    } }
{
    state items: Slots = [0; CAPACITY];
    state used: Count = 0;

    var data = none(u8);
    var status = Outcome.Cleared;
    if op == Action.Clear {
        items = [0; CAPACITY];
        used = 0;
    } else if op == Action.Send {
        if used == CAPACITY {
            status = Outcome.Full;
        } else {
            items[min(used, CAPACITY - 1)] = value;
            used = min(used + 1, CAPACITY);
            status = Outcome.Stored;
        }
    } else if used == 0 {
        status = Outcome.Empty;
    } else {
        data = some(items[0]);
        items = drop_first(items);
        used = max(used - 1, 0);
        status = Outcome.Received;
    }
    return Reply { status, data, size: used };
}
