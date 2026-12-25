struct Packet { present: bool, start: bool, seq: u8, sample: u8 }

fn transmit(value: u8, begin: bool) -> Packet
    ensures { result.present && result.start == (cold || begin) }
    ensures { result.sample == value }
    ensures { result.seq == if cold || begin { 0 } else { serial } }
    ensures { after(serial) == (result.seq + 1) % 256 && !after(cold) }
{
    state cold: bool = true;
    state serial: u8 = 0;
    invariant { !cold || serial == 0 }

    let start = cold || begin;
    let seq = if start { 0 } else { serial };
    serial = (seq + 1) % 256;
    cold = false;
    return Packet { present: true, start, seq, sample: value };
}

entry transmit every 1ms deadline 150us
    fallback Packet { present: false, start: false, seq: 0, sample: 0 };
