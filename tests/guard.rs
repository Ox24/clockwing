use clockwing_lang::{
    analyze, compile,
    core::{Image, Machine, Stamp},
    guard::{Cause, Guard, Offer, Signals, State},
    Profile, Program,
};

fn setup() -> (Program, Profile) {
    (
        compile(include_str!("../examples/diverter.cw")).unwrap(),
        Profile::parse(include_str!("../profiles/pac.host")).unwrap(),
    )
}

fn arm(session: u32, age: u32) -> Signals {
    Signals {
        arm: Some(session),
        sample_age: Some(age),
        ..Signals::quiet()
    }
}

fn opening() -> Image {
    let mut image = [0; 128];
    image[0] = 1;
    image
}

fn submit(epoch: u32, job: u32) -> Signals {
    Signals {
        offer: Some(Offer {
            session: epoch,
            job,
            status: 0,
            image: opening(),
        }),
        ..Signals::quiet()
    }
}

fn advance(g: &Guard<'_>, s: &mut State, target: u32) {
    let mut n = 0;
    while s.tick != target {
        g.step(s, Signals::quiet());
        n += 1;
        assert!(n <= 10_000, "unreachable tick");
    }
}

fn start(g: &Guard<'_>) -> State {
    let mut s = g.boot();
    advance(g, &mut s, 0);
    g.step(&mut s, arm(1, g.max_age()));
    assert!(s.released && !s.published);
    assert_eq!((s.cause, s.tick, s.job, s.session), (Cause::Ok, 1, 0, 1));
    s
}

#[test]
fn limits_distinguish_last_offer_gap_from_snapshot_age_and_deadline() {
    let (p, h) = setup();
    let g = Guard::new(&p, &h).unwrap();
    assert!(g.limits(1073, 1419).is_ok());
    assert!(g.limits(u64::MAX, u64::MAX).is_ok());
    assert_eq!(g.limits(1072, 1419).unwrap_err().lines().count(), 1);
    assert_eq!(g.limits(1073, 1418).unwrap_err().lines().count(), 1);
    let err = g.limits(1000, 420).unwrap_err();
    assert_eq!(err.lines().count(), 2);
    assert!(err.contains("tick 1074, a gap of 1073"));
    assert!(err.contains("346 us at release reaches 1419 us at tick 1073"));
}

#[test]
fn every_submission_tick_holds_then_publishes_or_refuses() {
    let (p, h) = setup();
    let g = Guard::new(&p, &h).unwrap();
    assert_eq!((g.cutoff(), g.due(), g.max_age()), (64, 74, 346));
    assert_eq!(g.silence_interval(), (1010, 1073));
    assert_eq!(g.last_held_age(), 1419);
    let initial = start(&g);
    for moment in 1..p.period {
        let mut s = initial.clone();
        let mut publications = 0;
        for t in 1..p.period {
            let input = if moment == t {
                submit(1, 0)
            } else {
                Signals::quiet()
            };
            g.step(&mut s, input);
            publications += u32::from(s.published);
            assert_eq!(s.published, t == 74 && moment <= 64);
            assert_eq!(
                s.visible,
                if t >= 74 && moment <= 64 {
                    opening()
                } else {
                    p.fallback
                }
            );
            assert_eq!(s.holding.is_some(), moment <= 64 && moment <= t && t < 74);
        }
        assert_eq!(publications, u32::from(moment <= 64));
        assert_eq!(
            s.cause,
            if moment <= 64 {
                Cause::Ok
            } else if moment <= 74 {
                Cause::Window
            } else {
                Cause::Missing
            }
        );
        assert_eq!(s.tick, 0);
    }
}

#[test]
fn disarm_keeps_fallback_until_a_later_session_and_resets_the_job_number() {
    let (p, h) = setup();
    let g = Guard::new(&p, &h).unwrap();
    let mut s = start(&g);
    g.step(&mut s, submit(1, 0));
    advance(&g, &mut s, 0);
    assert_eq!(s.visible, opening());
    g.step(
        &mut s,
        Signals {
            sample_age: Some(10),
            ..Signals::quiet()
        },
    );
    assert_eq!((s.session, s.job), (1, 1));
    advance(&g, &mut s, 74);
    assert_eq!(s.visible, opening());
    g.step(&mut s, Signals::quiet());
    assert_eq!(
        (s.visible, s.cause, s.holding),
        (p.fallback, Cause::Missing, None)
    );
    g.step(&mut s, submit(1, 1));
    assert_eq!(s.cause, Cause::Missing);
    g.step(&mut s, arm(2, 0));
    assert_eq!(s.cause, Cause::Arm);
    advance(&g, &mut s, 0);
    g.step(&mut s, arm(1, 0));
    assert_eq!(s.cause, Cause::Arm);
    advance(&g, &mut s, 0);
    g.step(&mut s, arm(2, 0));
    assert_eq!(
        (s.session, s.job, s.released, s.visible),
        (2, 0, true, p.fallback)
    );
    g.step(&mut s, submit(1, 0));
    assert_eq!(s.cause, Cause::Ticket);
    assert_eq!(s.holding, None);
}

#[test]
fn release_needs_a_trusted_fresh_snapshot_and_counters_never_silently_wrap() {
    let (p, h) = setup();
    let g = Guard::new(&p, &h).unwrap();
    for age in [0, 346, 347, u32::MAX] {
        let mut s = g.boot();
        advance(&g, &mut s, 0);
        g.step(&mut s, arm(1, age));
        assert_eq!(s.released, age <= 346);
        assert_eq!(s.cause, if age <= 346 { Cause::Ok } else { Cause::Stale });
    }
    let mut s = start(&g);
    s.tick = 0;
    g.step(&mut s, Signals::quiet());
    assert_eq!(s.cause, Cause::Sample);
    s.tick = 0;
    g.step(&mut s, arm(u32::MAX, 0));
    s.tick = 0;
    s.job = u32::MAX;
    g.step(
        &mut s,
        Signals {
            sample_age: Some(0),
            ..Signals::quiet()
        },
    );
    assert_eq!(
        (s.cause, s.job, s.session),
        (Cause::Exhausted, u32::MAX, u32::MAX)
    );
    s.tick = 0;
    g.step(&mut s, arm(1, 0));
    assert_eq!(s.cause, Cause::Arm);
}

#[test]
fn reject_status_range_padding_duplicate_and_bad_ticket() {
    let (p, h) = setup();
    let g = Guard::new(&p, &h).unwrap();
    for i in 0..128 {
        let mut bad = submit(1, 0);
        bad.offer.as_mut().unwrap().image[i] = 2;
        let mut s = start(&g);
        g.step(&mut s, bad);
        assert_eq!(
            (s.cause, s.visible, s.holding),
            (Cause::Image, p.fallback, None)
        );
    }
    for (event, expected) in [
        (submit(1, 1), Cause::Ticket),
        (submit(0, 0), Cause::Ticket),
        (arm(2, 0), Cause::Arm),
        (
            Signals {
                health: false,
                ..submit(1, 0)
            },
            Cause::Health,
        ),
    ] {
        let mut s = start(&g);
        g.step(&mut s, event);
        assert_eq!(
            (s.cause, s.visible, s.holding),
            (expected, p.fallback, None)
        );
    }
    for status in 1..=255 {
        let mut s = start(&g);
        let mut bad = submit(1, 0);
        bad.offer.as_mut().unwrap().status = status;
        g.step(&mut s, bad);
        assert_eq!(s.cause, Cause::Rejected);
    }
    let mut s = start(&g);
    g.step(&mut s, submit(1, 0));
    g.step(&mut s, submit(1, 0));
    assert_eq!((s.cause, s.holding), (Cause::Duplicate, None));
}

#[test]
fn health_preempts_any_edge_including_handoff_and_hold() {
    let (p, h) = setup();
    let g = Guard::new(&p, &h).unwrap();
    for when in [1, 63, 64, 65, 73, 74, 75, 999] {
        let mut s = start(&g);
        for t in 1..p.period {
            let mut input = if t == 1 {
                submit(1, 0)
            } else {
                Signals::quiet()
            };
            input.health = t != when;
            g.step(&mut s, input);
            if t >= when {
                assert_eq!(
                    (s.cause, s.visible, s.holding, s.published),
                    (Cause::Health, p.fallback, None, false)
                );
            }
        }
    }
}

#[test]
fn signed_unaligned_outputs_and_the_full_time_domain() {
    let p=compile("task Offset period 4294967295 deadline 100 fresh 100\ninput x : int[-31,31] at 0\noutput y : int[-31,31] at 123 fallback -3\nwrite y = x").unwrap();
    let mut h = Profile::parse(include_str!("../profiles/local.host")).unwrap();
    h.phase = 1;
    let g = Guard::new(&p, &h).unwrap();
    assert_eq!(g.boot().tick, u32::MAX - 1);
    assert_eq!(g.silence_interval(), (4_294_967_305, 4_294_967_328));
    assert_eq!(g.last_held_age(), 4_294_967_394);
    for n in [i32::MIN, -32, -31, -1, 0, 31, 32, i32::MAX] {
        let mut s = start(&g);
        let mut event = submit(1, 0);
        let offer = event.offer.as_mut().unwrap();
        offer.image.fill(0);
        offer.image[123..127].copy_from_slice(&n.to_le_bytes());
        g.step(&mut s, event);
        advance(&g, &mut s, g.due() + 1);
        assert_eq!(s.published, (-31..=31).contains(&n));
        assert_eq!(
            p.outputs[0].1.read(&s.visible),
            if s.published { n } else { -3 }
        );
    }
}

#[test]
fn the_guard_strengthens_the_local_model_and_rejects_bad_traces() {
    let mut p=compile("task X period 34 deadline 34 fresh 34\ninput x : bool at 0\noutput y : bool at 0 fallback false\nwrite y = x").unwrap();
    let h = Profile::parse(include_str!("../profiles/local.host")).unwrap();
    assert!(analyze(&p, &h).require().is_ok());
    assert!(Guard::new(&p, &h).is_err());
    p.period = 35;
    p.fresh = 33;
    assert!(analyze(&p, &h).require().is_ok());
    assert!(Guard::new(&p, &h).is_err());
    let (p, h) = setup();
    let g = Guard::new(&p, &h).unwrap();
    for s in [
        "",
        "0 observe\n0 observe",
        "1000000 observe",
        "1 sample 0",
        "1 arm",
        "1 submit 1 1 0 0 256",
        "2 unknown",
    ] {
        assert!(g.replay(s).is_err(), "{s:?}");
    }
    let rows = g.replay(include_str!("../traces/diverter.guard")).unwrap();
    assert!(rows.contains("2254 74 1 2 Missing 0 0 0 0 1"));
    assert!(rows.contains("5245 65 2 1 Window 0 0 0 0 1"));
}

#[test]
fn a_real_kernel_can_finish_then_miss_the_guard() {
    let (p, h) = setup();
    let g = Guard::new(&p, &h).unwrap();
    let mut s = g.boot();
    let task = p.task(h.commit);
    let mut machine = Machine::new(&task);
    let snapshot = p.image(&[1, 1, 0]).unwrap();
    for j in 0..3 {
        advance(&g, &mut s, 0);
        g.step(
            &mut s,
            Signals {
                arm: if j == 0 { Some(5) } else { None },
                sample_age: Some(235),
                ..Signals::quiet()
            },
        );
        let stamp = Stamp {
            age: 240,
            start: 5,
            expected: j,
            sequence: j,
            invalid: false,
        };
        let result = machine.prepare(&task, &snapshot, stamp).finish(48);
        assert_eq!(result.fault as u8, 0);
        // The result goes missing between software completion and publication.
        if j < 2 {
            advance(&g, &mut s, 60);
            g.step(
                &mut s,
                Signals {
                    offer: Some(Offer {
                        session: 5,
                        job: j,
                        status: 0,
                        image: *result.output,
                    }),
                    ..Signals::quiet()
                },
            );
        }
        advance(&g, &mut s, 75);
        assert_eq!(s.visible, if j == 1 { opening() } else { p.fallback });
        assert_eq!(s.published, j < 2);
    }
    assert_eq!(s.cause, Cause::Missing);
}
