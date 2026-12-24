// Sequence numbers wrap at 255. A gap requires an explicit restart.
enum Event { Data, Restart, Timeout }
enum Status { Accepted, Gap, Waiting }

fn receive(event: Event, seq: u8) -> Status
    ensures { event != Event.Timeout || result == Status.Waiting }
    ensures { after(ready) == (result == Status.Accepted) }
    ensures {
        after(expected) == if result == Status.Accepted {
            if seq == 255 { 0 } else { seq + 1 }
        } else {
            expected
        }
    }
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
        expected = if seq == 255 { 0 } else { seq + 1 };
    }
    return status;
}

entry receive sporadic 750us deadline 210us fallback Status.Waiting;
