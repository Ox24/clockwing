//! Cross-check the directed grid arithmetic, admission, FIFO replay and
//! counterexample paths. All clocks and dispatch costs here are synthetic.
use clockwing_lang::system::{Arrival, Dispatch, Manifest, Run, Slot, System, Witness};
use clockwing_lang::Check;

const CONFIG: &str = include_str!("../events/mixed.cws");
const HOST: &str = include_str!("../events/events.host");
const OFFSET: &str = include_str!("../events/offset.host");
const EVENT: &str = include_str!("../events/sporadic.host");
const TRACE: &str = include_str!("../events/mixed.txt");
const BAD: &str = include_str!("../events/overload.cws");
const SLOW: &str = include_str!("../events/slow.host");
const TIE: &str = include_str!("../events/tie.txt");
const CENTER: &str = include_str!("../programs/center.cw");
const FRAME: &str = include_str!("../programs/frames.cw");
const STREAM: &str = include_str!("../programs/stream.cw");

fn read(name: &str) -> Check<String> {
    Ok(match name {
        "events.host" => HOST,
        "offset.host" => OFFSET,
        "sporadic.host" => EVENT,
        "slow.host" => SLOW,
        "../programs/center.cw" => CENTER,
        "../programs/frames.cw" => FRAME,
        "../programs/stream.cw" => STREAM,
        _ => return Err(format!("unknown {name}")),
    }
    .to_owned())
}
fn make(raw: &str) -> Check<System> {
    System::build(Manifest::mixed(raw.into())?, read)
}
fn missed(raw: &str, trace: &str) -> Check<Witness> {
    System::witness(Manifest::mixed(raw.into())?, read, trace)
}
fn shifted(phase: u32) -> Check<System> {
    System::build(Manifest::mixed(CONFIG.into())?, |name| {
        if name == "offset.host" {
            Ok(OFFSET.replace("phase 200", &format!("phase {phase}")))
        } else {
            read(name)
        }
    })
}
fn release(t: u64, i: usize) -> Arrival {
    Arrival {
        release: t,
        handler: i,
        actual: None,
    }
}

#[test]
fn directional_lags_match_all_residues_without_a_hyperperiod_in_the_checker() {
    let slot = |period, phase| Slot {
        period,
        phase,
        length: 1,
    };
    for a in 1..=12 {
        for b in 1..=12 {
            for x in 0..a {
                for y in 0..b {
                    // For each x release, ask for the next y release. A
                    // product of the periods covers all alignments.
                    let lag = (x..a * b)
                        .step_by(a as usize)
                        .map(|t| {
                            (y..=a * b + b)
                                .step_by(b as usize)
                                .find(|u| *u >= t)
                                .unwrap()
                                - t
                        })
                        .min()
                        .unwrap();
                    assert_eq!(slot(a, x).lag(slot(b, y)).unwrap(), lag);
                }
            }
        }
    }
    let n = u64::MAX;
    assert_eq!(slot(n, n - 1).lag(slot(n, 0)), Ok(1));
    assert_eq!(slot(n, 0).lag(slot(n, n - 1)), Ok(n - 1));
    assert!(slot(0, 0).lag(slot(1, 0)).is_err());
    assert!(slot(2, 2).lag(slot(2, 0)).is_err());
}

#[test]
fn release_classes_are_explicit_and_never_promoted() {
    assert!(Manifest::events(CONFIG.into()).is_err());
    assert!(Manifest::parse(CONFIG.into()).is_err());
    for first in [
        "fifo 3000",
        "mixed",
        "mixed 99999999999",
        "mixed -1",
        "mixed 2 3",
        "",
    ] {
        assert!(make(&CONFIG.replace("mixed 3000", first)).is_err());
    }
    assert!(make(&CONFIG.replace("196608", "196607"))
        .unwrap_err()
        .contains("linear memory"));
    assert!(make(
        &CONFIG
            .replace("stream.cw", "center.cw")
            .replace("sporadic.host", "events.host")
    )
    .unwrap_err()
    .contains("at least one"));
    assert!(make(
        &CONFIG
            .replace("center.cw", "stream.cw")
            .replace("frames.cw", "stream.cw")
            .replace("offset.host", "events.host")
    )
    .unwrap_err()
    .contains("at least one"));
    let call = System::build(Manifest::mixed(CONFIG.into()).unwrap(), |name| {
        Ok(read(name)?.replace(" every 1ms", ""))
    })
    .unwrap_err();
    assert!(call.contains("isolated call"), "{call}");
}

#[test]
fn full_partial_and_zero_contributions_are_different() {
    let s = make(CONFIG).unwrap();
    let f = s.fifo().unwrap();
    assert_eq!(f.burst(), 80428);
    assert_eq!(f.bound(0), Some(53684));
    assert_eq!(f.bound(1), Some(52756));
    assert_eq!(f.bound(2), Some(80428));
    assert_eq!(f.bound(3), None);
    assert!(s.report().contains("[27672, 0, 26012]"));
    // The other periodic job can still have 4,672 ns outstanding at 55 us.
    let partial = shifted(55).unwrap();
    assert!(partial.report().contains("[4672, 26744, 26012]"));
    assert_eq!(partial.fifo().unwrap().bound(1), Some(57428));
    assert_eq!(partial.fifo().unwrap().bound(0), Some(53684));
    assert!(shifted(54).is_ok());
    let refused = shifted(53).unwrap_err();
    assert!(
        refused.contains("deficit 684 ns") && refused.contains("inconclusive"),
        "{refused}"
    );
    assert!(shifted(0).unwrap_err().contains("inconclusive"));
    assert_eq!(shifted(945).unwrap().fifo().unwrap().bound(0), Some(57428));
}

#[test]
fn jitter_equality_is_accepted_one_more_nanosecond_is_refused() {
    let at = make(&CONFIG.replace("3000", "5994")).unwrap();
    let mut q = at.fifo().unwrap();
    q.push(release(0, 2)).unwrap();
    assert_eq!(q.push(release(0, 0)).unwrap().start, 35000);
    let more = make(&CONFIG.replace("3000", "5995")).unwrap_err();
    assert!(
        more.contains("start jitter") && more.contains("deficit 2 ns"),
        "{more}"
    );
}

#[test]
fn complete_periodic_prefix_including_last_tie_is_mandatory() {
    let s = make(CONFIG).unwrap();
    for (text, why) in [
        ("0 2", "missing periodic"),
        ("0 0\n200000 2", "missing periodic"),
        ("0 0\n199999 1", "must arrive"),
        ("0 0\n200001 1", "missing periodic"),
        ("0 0\n0 0", "must arrive"),
        ("0 0\n0 2\n200000 1\n749999 2", "1 ns too early"),
        ("0 0\n200000 1\n199999 2", "nondecreasing"),
        ("18446744073709551615 2", "missing periodic"),
        ("0 3", "unknown handler"),
        ("0 0 3001 0", "exceeds setup"),
        ("0 0 3000 24673", "elapsed service"),
        ("0 0 1", "expected RELEASE"),
        ("", "empty event"),
    ] {
        let error = s.simulate(text).unwrap_err();
        assert!(error.contains(why), "{text}: {error}");
    }
    assert!(s.simulate("0 0\n0 2\n200000 1\n750000 2").is_ok());
    assert!(s.simulate("0 0\n200000 1\n1000000 2\n1000000 0").is_ok());
    let first = s.simulate(TRACE).unwrap();
    assert_eq!(first, s.simulate(TRACE).unwrap());
    assert_eq!(first.lines().count(), 13);
    assert!(first.contains("0 0 2 29012 53684 53684 146316"));
}

#[test]
fn refusal_is_atomic_completion_frees_a_place_and_new_queues_reset() {
    let s = make(CONFIG).unwrap();
    let mut q = s.fifo().unwrap();
    q.push(release(0, 2)).unwrap();
    assert!(q.complete().is_err());
    assert!(q.push(release(1, 0)).is_err());
    assert!(q
        .push(Arrival {
            actual: Some(Run {
                setup: 3001,
                service: 1
            }),
            ..release(0, 0)
        })
        .is_err());
    assert_eq!(
        q.push(release(0, 0)),
        Ok(Dispatch {
            pending: 2,
            start: 29012,
            finish: 53684,
            response: 53684,
            margin: 146316
        })
    );
    q.complete().unwrap();
    let mut restart = s.fifo().unwrap();
    let first = restart.push(release(0, 0)).unwrap();
    assert_eq!(first.pending, 1);
    assert_eq!(restart.push(release(first.finish, 2)).unwrap().pending, 1);
    let mut zero = s.fifo().unwrap();
    zero.push(Arrival {
        actual: Some(Run {
            setup: 0,
            service: 0,
        }),
        ..release(0, 0)
    })
    .unwrap();
    assert_eq!(zero.push(release(0, 2)).unwrap().pending, 1);
}

#[test]
fn a_conservative_refusal_does_not_prove_a_miss() {
    let close = CONFIG.replace("offset.host", "events.host");
    assert!(make(&close).is_err());
    assert!(missed(&close, "0 0\n0 1\n0 2")
        .unwrap_err()
        .contains("No guarantee follows"));
    assert!(missed(CONFIG, TRACE).is_err());
    assert!(make(BAD).unwrap_err().contains("inconclusive"));
    let w = missed(BAD, TIE).unwrap();
    assert!(w.report().contains("200002 ns") && w.report().contains("at least 2 ns"));
    assert!(missed(&BAD.replace("100001", "100000"), TIE).is_err());
    assert!(missed(BAD, "0 0\n0 1").is_err());
    // Validate the entire prefix, even after the first observed failure.
    assert!(missed(BAD, &format!("{TIE}\n1000000 1"))
        .unwrap_err()
        .contains("missing periodic"));
    assert!(missed(BAD, "0 1 1 0\n0 0").is_err());
    assert!(missed(BAD, &" ".repeat(16385)).is_err());
    let long = (0..129u64)
        .map(|i| format!("{} 0", i * 1000000))
        .collect::<Vec<_>>()
        .join("\n");
    assert!(missed(BAD, &long).unwrap_err().contains("128 releases"));
}

#[test]
fn certificates_bind_original_files_and_separate_both_claims() {
    let s = make(CONFIG).unwrap();
    let positive = s.certificate().unwrap();
    assert!(positive.contains("theorem deadlines : Verified manifest entries"));
    assert!(positive.contains("ClockwingMixed") && !positive.contains("Miss.refuted"));
    let negative = missed(BAD, TIE).unwrap().certificate().unwrap();
    assert!(negative.contains("theorem refuted : Miss.Refuted manifest traceBytes entries"));
    assert!(!negative.contains("theorem deadlines : Verified manifest entries"));
    assert_ne!(
        negative,
        missed(BAD, &format!("# same releases\n{TIE}"))
            .unwrap()
            .certificate()
            .unwrap()
    );
    assert_ne!(positive, shifted(201).unwrap().certificate().unwrap());
}
