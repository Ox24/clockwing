//! Observe a normal host's timer latency. No real-time priority or bus I/O.
use clockwing_lang::{analyze, compile, core::*, Profile};
use std::hint::black_box;
use std::time::{Duration, Instant};

fn charge(ns: u128) -> u32 {
    u32::try_from(ns.div_ceil(1000)).unwrap_or(u32::MAX)
}

fn main() {
    let p = compile(include_str!("diverter.cw")).unwrap();
    let h = Profile::parse(include_str!("../profiles/pac.host")).unwrap();
    analyze(&p, &h).require().unwrap();
    let task = p.task(h.commit);
    let mut machine = Machine::new(&task);
    let input = p.image(&[1, 1, 0]).unwrap();
    const N: u32 = 5000;
    let mut rows = Vec::with_capacity(N as usize);
    let origin = Instant::now();
    for cycle in 1..=N {
        let release = origin + Duration::from_micros(cycle as u64 * p.period as u64);
        while let Some(left) = release.checked_duration_since(Instant::now()) {
            if left.is_zero() {
                break;
            }
            std::thread::sleep(left);
        }
        let now = Instant::now();
        let wake = (now - release).as_nanos();
        let stamp = Stamp {
            expected: cycle,
            sequence: cycle,
            start: charge(wake),
            age: 0,
            invalid: false,
        };
        let pending = machine.prepare(black_box(&task), black_box(&input), stamp);
        let gate = Instant::now();
        let frame = pending.finish(charge((gate - release).as_nanos()));
        black_box(frame.output);
        let end = Instant::now();
        rows.push((
            cycle,
            wake,
            (gate - now).as_nanos(),
            (end - gate).as_nanos(),
            frame.fault,
        ));
    }
    println!("cycle,wake_ns,prepare_ns,finish_ns,status");
    for (cycle, wake, prepare, finish, status) in rows {
        println!("{cycle},{wake},{prepare},{finish},{status:?}");
    }
}
