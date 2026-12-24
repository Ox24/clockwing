// Reserve an unused slot. Only its owner may release it.
enum Request { Reserve, Release, Inspect }
type Slot = int[0..=1];

fn access(op: Request, slot: Slot, user: u8) -> u8?
    ensures { result == after(owners)[slot] }
    ensures { all i in 0..len(owners) { i == slot || after(owners)[i] == owners[i] } }
    ensures {
        result == match op {
            Request.Reserve => if owners[slot] == none(u8) { some(user) } else { owners[slot] },
            Request.Release => if owners[slot] == some(user) { none(u8) } else { owners[slot] },
            Request.Inspect => owners[slot],
        }
    }
{
    state owners: [u8?; 2] = [none(u8); 2];

    let old = owners[slot];
    match op {
        Request.Reserve => {
            if old == none(u8) {
                owners[slot] = some(user);
            }
        },
        Request.Release => {
            match old {
                some(id) => {
                    if id == user {
                        owners[slot] = none(u8);
                    }
                },
                none => { return none(u8); },
            }
        },
        Request.Inspect => { return old; },
    }
    return owners[slot];
}

entry access sporadic 2ms deadline 500us fallback none(u8);
