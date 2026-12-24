// Route one message or decline it. Every route has the same cost bound.
type Tag = int[0..=3];
struct Packet { tag: Tag, bytes: u16, urgent: bool }
struct Decision { queue: u8, accepted: bool }

fn route(msg: Packet, free: [u16; 4]) -> Decision
    requires { msg.bytes > 0 }
    ensures { !result.accepted || msg.bytes <= free[msg.tag] }
    ensures { result.accepted || result.queue == 0 }
{
    let room = free[msg.tag];
    var queue = 0;
    if msg.bytes <= room {
        queue = if msg.urgent { 1 } else { msg.tag + 2 };
    }
    return Decision { queue, accepted: queue != 0 };
}

entry route sporadic 500us deadline 160us fallback Decision { queue: 0, accepted: false };
