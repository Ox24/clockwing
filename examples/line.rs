//! Two periodic producers and a consumer. Nothing connects to a real plant.
use clockwing_lang::{
    analyze, compile,
    core::{io::*, *},
    Profile,
};

fn main() {
    let p = compile(include_str!("diverter.cw")).unwrap();
    let h = Profile::parse(include_str!("../profiles/pac.host")).unwrap();
    let r = analyze(&p, &h);
    r.require().unwrap();
    let task = p.task(h.commit);
    let mut machine = Machine::new(&task);
    let fields = [
        Field {
            source: 0,
            offset: 0,
            wire: Wire::Bit(3),
        }, // photoelectric sensor
        Field {
            source: 1,
            offset: 1,
            wire: Wire::Bit(0),
        }, // axis status word
        Field {
            source: 1,
            offset: 1,
            wire: Wire::Bit(4),
        },
    ];
    println!("cycle,read_us,eye_seq,axis_seq,oldest_us,elapsed_us,status,command_byte");
    for cycle in 1_u32..=12 {
        let start = cycle * 7 % (h.jitter + 1);
        let release = cycle as i64 * p.period as i64 + h.phase as i64;
        let now = release + start as i64;
        let axis_status = [0, if cycle == 11 { 0x11 } else { 0x01 }];
        let parts: [&[u8]; 2] = [&[0x08], &axis_status];
        let frames: [Frame; 2] = std::array::from_fn(|i| {
            let l = &h.links[i];
            let skew = if i == 0 {
                h.skew as i64
            } else {
                -(h.skew as i64)
            };
            let sample = cycle as i64 * p.period as i64 + l.epoch + skew;
            let latency = if cycle == 4 && i == 0 { 300 } else { l.latest };
            let missing = sample + latency > now;
            let seq = if missing { cycle - 1 } else { cycle };
            let age = (now - sample) as u32 + if missing { p.period } else { 0 };
            Frame {
                bytes: parts[i],
                sequence: seq,
                age: if cycle == 7 && i == 1 { 410 } else { age },
                valid: !(cycle == 9 && i == 1),
            }
        });
        let (image, stamp) = snapshot(&task, cycle, start, &frames, &fields);
        let candidate = machine.prepare(&task, &image, stamp);
        let elapsed = if cycle == 10 {
            p.deadline
        } else {
            start + r.cost as u32 - h.commit
        };
        let result = candidate.finish(elapsed);
        // Pack the two logical outputs into bits 2 and 3 of a mock command byte.
        let word = (result.output[0] << 2) | (result.output[1] << 3);
        println!(
            "{cycle},{now},{},{},{},{elapsed},{:?},{word}",
            frames[0].sequence, frames[1].sequence, stamp.age, result.fault
        );
        let expected = match cycle {
            4 => Fault::Sequence,
            7 => Fault::Stale,
            9 => Fault::Invalid,
            10 => Fault::Late,
            _ => Fault::Ok,
        };
        assert_eq!(result.fault, expected);
        assert_eq!(word, if matches!(cycle, 2 | 3 | 6) { 4 } else { 8 });
    }
}
