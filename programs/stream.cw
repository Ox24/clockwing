// Sequence numbers wrap at 255. A gap requires an explicit restart.
enum Event { Data, Restart, Timeout }
enum Status { Accepted, Gap, Waiting }

fn receive(event: Event, seq: u8) -> Status
    ensures { event != Event.Timeout || result == Status.Waiting }
    ensures { result != Status.Accepted || after(expected) == seq + 1 || seq == 255 }
{
    state expected: u8 = 0;
    state ready: bool = false;

    let status = match event {
        Event.Restart => Status.Accepted,
        Event.Data => if ready && seq == expected { Status.Accepted } else { Status.Gap },
        Event.Timeout => Status.Waiting,
    };
    ready = status == Status.Accepted;
    if ready {
        expected = min(seq + 1, 255);
        if seq == 255 { expected = 0; }
    }
    return status;
}

entry receive sporadic 750us deadline 210us fallback Status.Waiting;
