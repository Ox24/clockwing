use clockwing_lang::{
    compile,
    core::{domain::*, Fault},
    domain::{Domain, Timing, HEADER},
    Profile,
};
const DIV: &str = include_str!("../examples/diverter.cw");
const PAC: &str = include_str!("../profiles/pac.host");
const LOCAL: &str = include_str!("../profiles/local.host");
const LAYOUT: &str = include_str!("../devices/diverter.domain");
const CLEAN: &str = include_str!("../devices/diverter.csv");
const LOSS: &str = include_str!("../devices/loss.csv");
const LIMIT: &str = include_str!("../examples/limit.cw");
const SIGNED: &str = include_str!("../devices/limit.domain");
const SETTLE: &str = include_str!("../timed/settle.cw");
const SHARED: &str = include_str!("../devices/settle.domain");

fn id(job: u64) -> Id {
    Id { session: 7, job }
}
fn sources(job: u64) -> [Source; 2] {
    [0, 40000].map(|d| Source {
        id: id(job),
        nominal_ns: job * 1000000 - d,
        healthy: true,
    })
}
fn healthy(stations: u32, working_counter: u32) -> Health {
    Health {
        link_up: true,
        complete: true,
        working_counter,
        stations,
        all_operational: true,
        synchronized: true,
        coherent: true,
    }
}
fn good(job: u64, sources: &[Source]) -> Snapshot<'_> {
    Snapshot {
        id: id(job),
        read_ns: job * 1000000 + 200000,
        health: healthy(3, 6),
        sources,
        domain: &[8, 0, 1, 0, 0, 0x81, 0, 0],
    }
}

#[test]
fn three_endpoints_and_late_loss() {
    let p = compile(DIV).unwrap();
    let h = Profile::parse(PAC).unwrap();
    let d = Domain::parse(&p, &h, LAYOUT).unwrap();
    let t = d.timing();
    assert_eq!(t.band(), (357, 360));
    assert_eq!(t.tolerance(), 6);
    assert_eq!(t.center(), 358);
    assert_eq!(t.ceiling(), 77);
    assert_eq!(t.response, 74);
    assert_eq!(t.oldest, -55);
    assert!(d.describe().unwrap().contains("420 / 420"));
    assert_eq!(CLEAN.lines().next(), Some(HEADER));
    let out = d.replay(CLEAN, true).unwrap();
    assert!(out.contains("185000,420000,Match,Ok"));
    let bad = d.replay(LOSS, false).unwrap();
    let event = |j| bad.lines().nth(j).unwrap().split(',').collect::<Vec<_>>();
    assert_eq!(event(3)[3], "WorkingCounter");
    assert_eq!(event(3)[4], "0800010000890100");
    assert_eq!(
        &event(3)[8..15],
        [
            "Held",
            "7",
            "2",
            "Ok",
            "0800010000850000",
            "1185000",
            "1420000"
        ]
    );
    assert_eq!(event(3)[16], "Fallback|Lost|Held|Age|Deadline|Marker");
    assert_eq!(event(3)[15], "Mismatch");
    assert_eq!(event(10)[15], "Unknown");
    assert_eq!(event(12)[15], "Match");
    assert_eq!(event(12)[8], "Held");
    assert_eq!(event(5)[3], "SourceGeneration(1)");
    assert_eq!(event(7)[3], "Generation");
    assert_eq!(event(9)[16], "Delay");
    assert_eq!(event(10)[8], "Aperture");
    assert_eq!(event(11)[3], "Work");
    assert_eq!(event(12)[3], "Locked");
    assert_eq!(event(13)[4], "0800010000890100");
    assert_eq!(event(14)[5], "LateReceipt");
    assert_eq!(event(16)[3], "Link");
    assert!(d
        .replay(LOSS, true)
        .unwrap_err()
        .contains("failed the observation audit"));
    for (from, to, why) in [
        ("360 5", "356 5", "setup misses by 1"),
        ("360 5", "361 5", "sample age misses by 1"),
        ("220 420", "184 420", "latch deadline misses by 1"),
        ("32 86", "32 90", "setup misses by 1"),
        ("12 4", "12 847", "previous hold misses by 1"),
        ("360 5", "359 7", "REJECTED"),
    ] {
        let q = Domain::parse(&p, &h, &LAYOUT.replace(from, to)).unwrap();
        assert!(
            q.describe().unwrap_err().contains(why),
            "{to} {:?}",
            q.describe()
        );
        assert!(q.bind().is_err() && q.lean().is_err() && q.rust().is_err());
    }
}

#[test]
fn layouts_require_total_exclusive_bindings() {
    let p = compile(DIV).unwrap();
    let h = Profile::parse(PAC).unwrap();
    for (from, to) in [
        ("8 3 6", "0 3 6"),
        ("8 3 6", "4097 3 6"),
        ("8 3 6", "8 0 6"),
        ("8 3 6", "8 3 0"),
        ("32 86", "87 86"),
        ("latch 360 5", "latch 360 5\nlatch 360 5"),
        ("12 4", "12 4 0"),
        ("limits", "limit"),
        ("axis", "oops"),
        ("eye", "axis"),
        ("bit4", "bit0"),
        ("bit4", "bit8"),
        ("marker 6 bit0", "marker 8 bit0"),
        ("marker 6 bit0", "marker 6 i16"),
        ("marker 6 bit0", "marker 6 bit8"),
        ("marker 6 bit0", "marker 5 bit3"),
        ("marker 6 bit0", "marker 2 bit0"),
        ("marker 6 bit0", "marker 6 bit0\nmarker 6 bit1"),
        ("bit4", "i16"),
        ("bit2", "bit3"),
        ("5 bit2", "2 bit4"),
        ("5 bit2", "8 bit2"),
        ("5 bit3", "5 i32"),
        ("detected", "ready"),
        ("divert ", "inhibit "),
        ("write inhibit      5 bit3", ""),
        ("read blocked  axis 2 bit4", ""),
    ] {
        assert!(
            Domain::parse(&p, &h, &LAYOUT.replace(from, to)).is_err(),
            "{from} → {to}"
        );
    }
    let h = Profile::parse(LOCAL).unwrap();
    let p = compile(LIMIT).unwrap();
    for (from, to) in [
        ("11 i16", "8 i16"),
        ("11 i16", "13 i16"),
        ("1 i16", "1 i32"),
        ("3 i32", "11 i32"),
    ] {
        assert!(Domain::parse(&p, &h, &SIGNED.replace(from, to)).is_err());
    }
    let p = compile(&LIMIT.replace("-32768", "-32769")).unwrap();
    assert!(Domain::parse(&p, &h, SIGNED).is_err());
}

#[test]
fn group_health_and_source_metadata_gate_state() {
    let p = compile(DIV).unwrap();
    let h = Profile::parse(PAC).unwrap();
    let d = Domain::parse(&p, &h, LAYOUT).unwrap();
    let ids = sources(2);
    let mut stale = ids;
    stale[0].id.session = 6;
    let mut old = ids;
    old[1].nominal_ns -= 1;
    let mut sick = ids;
    sick[0].healthy = false;
    let base = healthy(3, 6);
    let cases = [
        (
            Health {
                link_up: false,
                ..base
            },
            &ids[..],
            Reject::Link,
        ),
        (
            Health {
                stations: 2,
                ..base
            },
            &ids[..],
            Reject::Stations,
        ),
        (
            Health {
                all_operational: false,
                ..base
            },
            &ids[..],
            Reject::Operational,
        ),
        (
            Health {
                complete: false,
                ..base
            },
            &ids[..],
            Reject::Incomplete,
        ),
        (
            Health {
                working_counter: 7,
                ..base
            },
            &ids[..],
            Reject::WorkingCounter,
        ),
        (
            Health {
                synchronized: false,
                ..base
            },
            &ids[..],
            Reject::Synchronization,
        ),
        (base, &ids[..1], Reject::SourceCount),
        (base, &old[..], Reject::SourceTime(1)),
        (base, &stale[..], Reject::SourceGeneration(0)),
        (base, &sick[..], Reject::SourceHealth(0)),
    ];
    for (health, src, reject) in cases {
        let mut c = d.bind().unwrap().start(id(1));
        for j in 1..=4 {
            let tags = sources(j);
            let mut r = good(j, &tags);
            if j == 2 {
                r.health = health;
                r.sources = src;
            }
            let mut shadow = [0x55; 8];
            let o = c.offer(r, &mut shadow, || j * 1000000 + 244000).unwrap();
            assert_eq!(o.rejected, (j == 2).then_some(reject));
            assert_eq!(o.input_age_us, (j != 2).then_some(255));
            assert_eq!(o.fault, if j == 2 { Fault::Invalid } else { Fault::Ok });
            assert_eq!(
                shadow,
                [
                    8,
                    0,
                    1,
                    0,
                    0,
                    if j == 4 { 0x85 } else { 0x89 },
                    (j % 2) as u8,
                    0
                ]
            );
            c.handed(o.id, o.until_ns).unwrap();
        }
    }
}

#[test]
fn late_or_untrusted_handoff_stops_until_rearmed() {
    let p = compile(DIV).unwrap();
    let h = Profile::parse(PAC).unwrap();
    let d = Domain::parse(&p, &h, LAYOUT).unwrap();
    let tags = sources(1);
    let fresh = || d.bind().unwrap().start(id(1));
    for (offset, gate, error) in [
        (179999, 1244000, Stop::BadTime),
        (200001, 1244000, Stop::Wake),
        (200000, 1199999, Stop::BadTime),
        (200000, 1244001, Stop::Work),
    ] {
        let mut c = fresh();
        let mut out = [4; 8];
        let mut r = good(1, &tags);
        r.read_ns = 1000000 + offset;
        assert_eq!(c.offer(r, &mut out, || gate).unwrap_err(), error);
        assert_eq!(out, [4; 8]);
        assert_eq!(c.expected(), None);
        assert!(c.rearm(id(2)).is_err());
        assert!(c.rearm(Id { session: 8, job: 1 }).is_err());
        c.rearm(Id { session: 8, job: 2 }).unwrap();
        assert!(c.expected().is_some());
    }
    let mut out = [0; 8];
    let mut r = good(1, &tags);
    r.health.coherent = false;
    assert_eq!(
        fresh().offer(r, &mut out, || panic!()).unwrap_err(),
        Stop::Incoherent
    );
    assert_eq!(
        fresh()
            .offer(good(1, &tags), &mut out[1..], || panic!())
            .unwrap_err(),
        Stop::Image
    );
    assert_eq!(fresh().handed(id(1), 1244000), Err(Stop::UnexpectedReceipt));
    let mut c = fresh();
    let o = c.offer(good(1, &tags), &mut out, || 1244000).unwrap();
    assert_eq!(o.until_ns, 1254000);
    assert_eq!(
        c.offer(good(2, &tags), &mut out, || panic!()).unwrap_err(),
        Stop::MissingReceipt
    );
    assert_eq!(
        c.offer(good(2, &tags), &mut out, || panic!()).unwrap_err(),
        Stop::Locked
    );
    for (receipt, time, error) in [
        (id(2), 1244000, Stop::WrongReceipt),
        (id(1), 1243999, Stop::BadTime),
        (id(1), 1254001, Stop::LateReceipt),
    ] {
        let mut c = fresh();
        let _o = c.offer(good(1, &tags), &mut out, || 1244000).unwrap();
        assert_eq!(c.handed(receipt, time), Err(error));
        assert_eq!(c.expected(), None);
    }
    let mut c = d.bind().unwrap().start(id(u64::MAX));
    assert_eq!(
        c.offer(good(1, &tags), &mut out, || panic!()).unwrap_err(),
        Stop::Exhausted
    );
}

#[test]
fn all_signed_words_and_mixed_byte_bits() {
    let p = compile(LIMIT).unwrap();
    let h = Profile::parse(LOCAL).unwrap();
    let d = Domain::parse(&p, &h, SIGNED).unwrap();
    let mut c = d.bind().unwrap().start(id(0));
    for (j, request) in (i16::MIN..=i16::MAX).enumerate() {
        let j = j as u64;
        let mut bytes = [0x9a; 14];
        bytes[1..3].copy_from_slice(&request.to_le_bytes());
        bytes[3..7].copy_from_slice(&(-1999i32).to_le_bytes());
        bytes[7..9].copy_from_slice(&999i16.to_le_bytes());
        let t = j * 250000;
        let snap = Snapshot {
            id: id(j),
            read_ns: t,
            health: healthy(2, 4),
            sources: &[],
            domain: &bytes,
        };
        let mut out = [0x77; 14];
        let offer = c.offer(snap, &mut out, || t + 46000).unwrap();
        assert_eq!(offer.fault, Fault::Ok);
        c.handed(id(j), offer.until_ns).unwrap();
        bytes[11..13].copy_from_slice(&request.clamp(-1999, 999).to_le_bytes());
        assert_eq!(out, bytes);
    }
    let p = compile(SETTLE).unwrap();
    let d = Domain::parse(&p, &h, SHARED).unwrap();
    let mut c = d.bind().unwrap().start(id(0));
    let mut n = 0;
    for b in 0..=255u8 {
        for attempt in 0..4 {
            let t = n * 1000000;
            let bytes = [if attempt == 0 { b & !64 } else { b }, !b];
            let snap = Snapshot {
                id: id(n),
                read_ns: t,
                health: healthy(1, 3),
                sources: &[],
                domain: &bytes,
            };
            let mut out = [0; 2];
            let o = c.offer(snap, &mut out, || t + 1).unwrap();
            c.handed(id(n), o.until_ns).unwrap();
            assert_eq!(out[0] & !14, bytes[0] & !14);
            assert_eq!(out[1], !b);
            if attempt == 3 {
                assert_eq!(out[0] & 14, if b & 64 == 64 { 6 } else { 0 });
            }
            n += 1;
        }
    }
}

#[test]
fn terminal_tick_uncertainty_is_not_dropped() {
    let p = compile(SETTLE).unwrap();
    let h = Profile::parse(LOCAL).unwrap();
    let d = Domain::parse(&p, &h, SHARED).unwrap();
    assert_eq!(d.timing().band(), (145, 145));
    let clean = d
        .replay(include_str!("../devices/settle.csv"), true)
        .unwrap();
    assert!(clean.contains("2,3,Ok,-,c7aa"));
    let csv = include_str!("../devices/ticks.csv");
    let r = d.replay(csv, false).unwrap();
    assert!(r.contains("2,2,Clock,Resolution(0),c1aa"));
    assert!(r.contains("2,6,Late,Response(0),c1aa"));
    assert!(r.contains("2,9,Ok,-,c7aa"));
    assert!(d.replay(csv, true).is_err());
    let mut c = d.bind().unwrap().start(id(u32::MAX as u64));
    for i in 0..3 {
        let n = i + u32::MAX as u64;
        let t = n * 1000000;
        let r = Snapshot {
            id: id(n),
            read_ns: t,
            health: healthy(1, 3),
            sources: &[],
            domain: &[64, 0],
        };
        let o = c.offer(r, &mut [0; 2], || t + 1).unwrap();
        assert_eq!(o.fault, if i == 1 { Fault::Sequence } else { Fault::Ok });
        c.handed(id(n), o.until_ns).unwrap();
    }
}

#[test]
fn invalid_log_and_ambiguous_register() {
    let p = compile(DIV).unwrap();
    let h = Profile::parse(PAC).unwrap();
    let d = Domain::parse(&p, &h, LAYOUT).unwrap();
    for bad in [
        CLEAN.replace("session,job", "session"),
        HEADER.into(),
        CLEAN.replace("7,2,7,2", "7,3,7,2"),
        CLEAN.replace("1340000", "1253999"),
        CLEAN.replace("7,2,7,2", "8,2,7,2"),
        CLEAN.replace("2365000", "1365000"),
        CLEAN.replace("0000/1|", "xyz/1|"),
        CLEAN
            .replace("1200000", "1200001")
            .replace("1244000", "1244002"),
        CLEAN.replace("0000/1|", "0000/1//|"),
    ] {
        assert!(d.replay(&bad, false).is_err(), "{bad}");
    }
    for (arrive, word) in [
        ("1353000", "Current"),
        ("1353001", "Aperture"),
        ("1369000", "Aperture"),
        ("1369001", "Initial"),
        ("2340000", "Tied"),
        ("2340001", "Held"),
    ] {
        let first = if arrive.starts_with('1') { 1 } else { 2 };
        let s = d.replay(&CLEAN.replace("1340000", arrive), false).unwrap();
        assert_eq!(s.lines().nth(first).unwrap().split(',').nth(8), Some(word));
    }
}

// Independent endpoint test. Vary arrival, both device edges, and
// earliest sample directly, without calling the compiler's interval code.
fn safe(t: Timing) -> bool {
    for h in [0, t.response] {
        for delay in [t.early, t.late] {
            for a in [-t.uncertainty, t.uncertainty] {
                for b in [-t.uncertainty, t.uncertainty] {
                    let current = t.target + a;
                    let previous = t.target - t.period + b;
                    let arrival = t.phase + h + delay;
                    if arrival <= previous + t.hold
                        || arrival + t.setup > current
                        || current - t.phase > t.due
                        || current - t.oldest > t.age
                    {
                        return false;
                    }
                }
            }
        }
    }
    true
}

#[test]
fn bounded_phase_model_matches_all_corners() {
    let mut t = Timing {
        period: 9,
        phase: 2,
        response: 3,
        early: 1,
        late: 2,
        setup: 1,
        hold: 1,
        due: 11,
        oldest: -1,
        age: 15,
        target: 0,
        uncertainty: 0,
    };
    for k in 0..900 {
        t.period = 3 + k % 14;
        t.phase = (k / 5) % t.period;
        t.response = 1 + (k / 11) % t.period;
        t.early = (k / 7) % 3;
        t.late = t.early + k % 5;
        t.setup = k / 13 % 4;
        t.hold = k / 23 % 4;
        t.oldest = t.phase - k % 7;
        t.due = 2 + k / 7 % 16;
        t.age = 3 + k / 11 % 17;
        for u in 0..=9 {
            t.uncertainty = u;
            let (lo, hi) = t.band();
            let mut hit = false;
            for x in 0..=38 {
                t.target = x;
                let ok = safe(t);
                assert_eq!(ok, (lo..=hi).contains(&x), "{t:?}");
                hit |= ok;
            }
            assert_eq!(hit, u <= t.tolerance());
            assert_eq!(hit, t.response <= t.ceiling());
        }
    }
}
