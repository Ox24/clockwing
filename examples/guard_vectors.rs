//! Binary simulation vectors for validation/guard_sim.py. No clock or I/O device.
//! Each record has 42 input words and 71 expected state words, little endian.
use clockwing_lang::{
    compile,
    core::{Image, Machine, Stamp},
    guard::{Guard, Offer, Signals, State},
    Profile, Program,
};
use std::io::{BufWriter, Write};

fn record(file: &mut impl Write, reset: bool, e: Signals, s: &State) {
    let offer = e.offer.unwrap_or(Offer {
        session: 0,
        job: 0,
        status: 0,
        image: [0; 128],
    });
    let inputs = [
        reset as u32,
        e.health as u32,
        e.arm.is_some() as u32,
        e.arm.unwrap_or(0),
        e.sample_age.is_some() as u32,
        e.sample_age.unwrap_or(0),
        e.offer.is_some() as u32,
        offer.session,
        offer.job,
        offer.status as u32,
    ];
    let outputs = [
        s.tick,
        s.session,
        s.job,
        s.cause as u32,
        s.released as u32,
        s.published as u32,
        s.holding.is_some() as u32,
    ];
    for x in inputs {
        file.write_all(&x.to_le_bytes()).unwrap();
    }
    file.write_all(&offer.image).unwrap();
    for x in outputs {
        file.write_all(&x.to_le_bytes()).unwrap();
    }
    file.write_all(&s.visible).unwrap();
    file.write_all(&s.holding.unwrap_or([0; 128])).unwrap();
}

fn candidate(p: &Program, index: usize) -> Image {
    let mut image = [0; 128];
    for (i, (_, port)) in p.outputs.iter().enumerate() {
        port.write(
            &mut image,
            if (i + index).is_multiple_of(2) {
                port.low
            } else {
                port.high
            },
        );
    }
    image
}

fn main() {
    let args: Vec<_> = std::env::args().skip(1).collect();
    assert_eq!(args.len(), 2, "pass task and host paths");
    let p = compile(&std::fs::read_to_string(&args[0]).unwrap()).unwrap();
    let h = Profile::parse(&std::fs::read_to_string(&args[1]).unwrap()).unwrap();
    let g = Guard::new(&p, &h).unwrap();
    let mut out = BufWriter::new(std::io::stdout().lock());
    // Limit this corpus generator to the small research profiles.
    assert!(p.period <= 10_000 && h.phase <= 1_000 && g.due() <= 1_000 && g.cutoff() >= 3);
    let task = p.bind(&h).unwrap();
    let input = p
        .image(
            &p.inputs
                .iter()
                .map(|(_, port)| 0.clamp(port.low, port.high))
                .collect::<Vec<_>>(),
        )
        .unwrap();
    let mut machine = Machine::new(&task);
    let mut s = g.boot();
    record(&mut out, true, Signals::quiet(), &s);
    // Link a real kernel for two complete periods. At each release the input
    // snapshot is ready, and the result becomes visible only after handoff.
    let mut pending = None;
    for _ in 0..h.phase + 2 * p.period {
        let mut e = Signals::quiet();
        if s.tick == 0 {
            e.sample_age = Some(0);
            let j = if s.session == 0 {
                e.arm = Some(1);
                0
            } else {
                s.job + 1
            };
            let stamp = Stamp {
                age: 0,
                start: 0,
                sequence: j,
                expected: j,
                invalid: false,
            };
            // The snapshot is pinned at release. A clocked kernel stages
            // at its work limit, ahead of the independent offer cutoff.
            let finish = task.clock.map_or(g.cutoff(), |b| b.work - task.commit);
            let result = machine.prepare(&task, &input, stamp).finish(finish);
            assert_eq!(result.fault as u8, 0);
            pending = Some(Offer {
                session: 1,
                job: j,
                status: 0,
                image: *result.output,
            });
        }
        if s.tick == g.cutoff() {
            e.offer = pending.take();
        }
        g.step(&mut s, e);
        record(&mut out, false, e, &s);
    }

    // Exercise the guard in isolation. Some otherwise well-typed outputs
    // deliberately violate the application's logic. The guard checks range,
    // ownership and time, and does not recompute the application.
    for case in 0..96 {
        s = g.boot();
        let kind = case % 24;
        let epoch = if case >= 72 { u32::MAX } else { case + 1 };
        record(&mut out, true, Signals::quiet(), &s);
        let mut reply = Offer {
            session: epoch,
            job: 0,
            status: 0,
            image: candidate(&p, case as usize),
        };
        match kind {
            8 => reply.session = 0,
            9 => reply.job = u32::MAX,
            10 => reply.status = 255,
            11 => reply.image.fill(255),
            _ => (),
        }
        let send = match kind {
            0 => 1,
            1 => g.cutoff() - 1,
            2 => g.cutoff(),
            3 => g.cutoff() + 1,
            4 => g.due(),
            5 => g.due() + 1,
            6 => u32::MAX,
            _ => 2,
        };
        for time in 0..=h.phase + g.due() + 2 {
            let mut e = Signals::quiet();
            if time == h.phase {
                e.arm = Some(if kind == 19 { 0 } else { epoch });
                e.sample_age = match kind {
                    12 => Some(g.max_age() + 1),
                    13 => Some(u32::MAX),
                    14 => None,
                    15 => Some(0),
                    _ => Some(g.max_age()),
                };
                if kind == 20 {
                    e.offer = Some(reply);
                }
            }
            if time > h.phase {
                let t = time - h.phase;
                if t == send || (kind == 7 && t == 3) {
                    e.offer = Some(reply)
                }
                if kind == 16 && t == g.due()
                    || kind == 17 && t == g.due() + 1
                    || kind == 18 && t == 1
                {
                    e.health = false;
                }
                if kind == 21 && t == 3 {
                    e.arm = Some(9);
                }
                if kind == 22 && t == g.due() + 2 {
                    e.offer = Some(reply);
                }
                if kind == 23 && t == g.cutoff() + 1 {
                    e.offer = Some(reply);
                }
            }
            g.step(&mut s, e);
            record(&mut out, false, e, &s);
        }
    }
    out.flush().unwrap();
}
