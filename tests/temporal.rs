use clockwing_lang::{
    analyze, capacity, compile, core::*, lean, prove, replay, words, Coverage, Profile,
};

const SOURCE: &str = include_str!("../timed/settle.cw");
const HOST: &str = include_str!("../profiles/local.host");
const TRACE: &str = include_str!("../timed/settle.trace");

fn stamp(job: u32, start: u32) -> Stamp {
    Stamp {
        expected: job,
        sequence: job,
        start,
        ..Stamp::default()
    }
}

fn scan(vm: &mut Machine, t: &Task, s: Stamp, elapsed: u32, input: u8) -> (Fault, [u8; 3]) {
    let mut image = [0; 128];
    image[0] = input;
    let r = vm.prepare(t, &image, s).finish(elapsed);
    (r.fault, r.output[..3].try_into().unwrap())
}

#[test]
fn first_observation_is_zero_and_only_sample_span_can_qualify() {
    let p = compile(SOURCE).unwrap();
    let t = p.task(10);
    let mut vm = Machine::new(&t);
    assert_eq!(p.states.len(), 4);
    assert_eq!(std::mem::size_of::<Machine>(), 1280);
    for (job, (input, start, result)) in [
        (1, 10, [0, 0, 0]),
        (1, 5, [0, 0, 0]),
        (1, 0, [0, 0, 0]),
        (1, 8, [1, 1, 0]),
        (1, 0, [1, 0, 0]),
        (0, 0, [0, 0, 1]),
        (0, 10, [0, 0, 0]),
        (1, 5, [0, 0, 0]),
        (1, 10, [0, 0, 0]),
        (1, 5, [1, 1, 0]),
    ]
    .into_iter()
    .enumerate()
    {
        assert_eq!(
            scan(&mut vm, &t, stamp(job as u32, start), 100, input),
            (Fault::Ok, result)
        );
    }
    for k in 10..5000 {
        assert_eq!(
            scan(&mut vm, &t, stamp(k, 0), 100, 1),
            (Fault::Ok, [1, 0, 0])
        );
        assert_eq!(vm.state()[0], 3);
    }
    assert_eq!(vm.state()[CLOCK_ACTIVE], 1);
    assert_eq!(vm.state()[CLOCK_JOB], 4999);
    assert!(replay(&p, &Profile::parse(HOST).unwrap(), TRACE)
        .unwrap()
        .contains("10 Sequence"));
}

#[test]
fn small_histories_match_unbounded_timestamps_and_independent_edge_oracle() {
    // All 6^5 histories at P=4 and J=2, with a threshold on either side of
    // both period boundaries. No counting or saturation in the oracle.
    for d in [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16] {
        let src = SOURCE
            .replace(
                "period 1000 deadline 180 fresh 150",
                "period 4 deadline 4 fresh 4",
            )
            .replace("jitter 10", "jitter 2")
            .replace("for 2000", &format!("for {d}"));
        let p = compile(&src).unwrap();
        let t = p.task(1);
        for mut row in 0..6_u32.pow(5) {
            let mut first = None;
            let mut old = false;
            let mut vm = Machine::new(&t);
            for k in 0..5 {
                let x = (row % 6) >= 3;
                let u = row % 3;
                row /= 6;
                let now = k * 4 + u;
                if x {
                    first.get_or_insert(now);
                } else {
                    first = None;
                }
                let on = first.is_some_and(|a| now - a >= d);
                let result = [on as u8, (on && !old) as u8, (!on && old) as u8];
                assert_eq!(
                    scan(&mut vm, &t, stamp(k, u), u, x as u8),
                    (Fault::Ok, result)
                );
                old = on;
            }
        }
    }
}

#[test]
fn sequence_clock_validity_freshness_and_priority_reset_every_cell() {
    let p = compile(SOURCE).unwrap();
    let t = p.task(10);
    for (bad, end, value, e) in [
        (
            Stamp {
                invalid: true,
                sequence: 12,
                ..stamp(9, 11)
            },
            0,
            2,
            Fault::Invalid,
        ),
        (
            Stamp {
                sequence: 12,
                ..stamp(9, 11)
            },
            0,
            2,
            Fault::Sequence,
        ),
        (stamp(9, 11), 0, 2, Fault::Sequence),
        (stamp(2, 0), 10, 1, Fault::Sequence),
        (stamp(3, 11), 0, 2, Fault::Clock),
        (stamp(3, 10), 9, 1, Fault::Clock),
        (stamp(3, 10), 180, 2, Fault::Input),
        (stamp(3, 10), 171, 1, Fault::Late),
        (
            Stamp {
                age: 52,
                ..stamp(3, 10)
            },
            100,
            1,
            Fault::Stale,
        ),
    ] {
        let mut vm = Machine::new(&t);
        for k in 0..3 {
            assert_eq!(scan(&mut vm, &t, stamp(k, 1), 90, 1).0, Fault::Ok);
        }
        assert_eq!(scan(&mut vm, &t, bad, end, value), (e, [0; 3]));
        assert_eq!(vm.state(), &t.initial);
        assert_eq!(
            scan(&mut vm, &t, stamp(123, 10), 100, 1),
            (Fault::Ok, [0; 3])
        );
        assert_eq!(vm.state()[0], 1);
    }
}

#[test]
fn consecutive_u32_steps_cross_signed_midpoint_but_never_wrap() {
    let p = compile(SOURCE).unwrap();
    let t = p.task(10);
    for first in [i32::MAX as u32 - 1, u32::MAX - 2] {
        let mut vm = Machine::new(&t);
        for i in 0..=2 {
            assert_eq!(
                scan(&mut vm, &t, stamp(first + i, 0), 100, 1),
                (Fault::Ok, if i == 2 { [1, 1, 0] } else { [0; 3] })
            );
        }
        assert_eq!(vm.state()[CLOCK_JOB] as u32, first + 2);
        if first + 2 == u32::MAX {
            assert_eq!(
                scan(&mut vm, &t, stamp(0, 0), 100, 1),
                (Fault::Sequence, [0; 3])
            );
            assert_eq!(scan(&mut vm, &t, stamp(1, 0), 100, 1), (Fault::Ok, [0; 3]));
        }
    }
}

#[test]
fn no_reserved_identifiers_in_legacy_tasks_and_zero_clock_is_enforced() {
    let src = "task Rise period 1000 deadline 200 fresh 200
input clock : bool at 0
output delay : bool at 0 fallback false
let rise = clock
let fall = !rise
write delay = !fall";
    let p = compile(src).unwrap();
    assert_eq!(p.clock(), None);
    let t = p.task(10);
    let mut vm = Machine::new(&t);
    for k in [1, 7, 4] {
        assert_eq!(
            scan(&mut vm, &t, stamp(k, 15), 20, 1),
            (Fault::Ok, [1, 0, 0])
        );
    }
    let clocked = compile(&src.replace("input clock", "clock jitter 0\ninput clock")).unwrap();
    let t = clocked.task(10);
    let mut vm = Machine::new(&t);
    assert_eq!(scan(&mut vm, &t, stamp(1, 0), 20, 1).0, Fault::Ok);
    assert_eq!(scan(&mut vm, &t, stamp(5, 0), 20, 1).0, Fault::Sequence);
    assert_eq!(scan(&mut vm, &t, stamp(6, 1), 20, 1).0, Fault::Clock);
}

#[test]
fn reachability_explores_nonzero_offsets_and_reports_an_input_witness() {
    let p = compile(SOURCE).unwrap();
    assert_eq!(
        prove(&p, 968).unwrap(),
        Coverage {
            states: 44,
            transitions: 968,
            refused: 0
        }
    );
    assert!(prove(&p, 967).unwrap_err().contains("INCONCLUSIVE"));
    let bad = SOURCE.replace("for 2000", "for 2001") + "\nensures !stable\n";
    let trace = prove(&compile(&bad).unwrap(), 20000).unwrap_err();
    assert!(
        trace.contains("failed on release 3")
            && trace.contains("snapshot offset: 1 us")
            && trace.contains("[[1, 0], [1, 0], [1, 1]]"),
        "{trace}"
    );
}

#[test]
fn failed_postcondition_resets_timer_and_ordinary_state() {
    let p = compile(
        &(SOURCE.replace(
            "delay stable",
            "state ok : bool = true\nnext ok = false\ndelay stable",
        ) + "\nensures !result(entered)"),
    )
    .unwrap();
    let t = p.task(10);
    let mut vm = Machine::new(&t);
    for k in 0..2 {
        assert_eq!(scan(&mut vm, &t, stamp(k, 5), 100, 1).0, Fault::Ok);
        assert_eq!(vm.state()[0], 0);
    }
    assert_eq!(
        scan(&mut vm, &t, stamp(2, 5), 100, 1),
        (Fault::Postcondition, [0; 3])
    );
    assert_eq!(vm.state(), &t.initial);
    assert_eq!(vm.state()[0], 1);
}

#[test]
fn shared_clock_charges_for_all_slots_and_checks_host_before_emission() {
    let p = compile(SOURCE).unwrap();
    let mut h = Profile::parse(HOST).unwrap();
    assert_eq!(p.block_count(), 3);
    assert_eq!(p.code.len(), 43);
    assert_eq!(analyze(&p, &h).response, 116);
    assert_eq!(capacity(&p, &h), 43);
    let listing = lean(&p, &h).unwrap();
    assert!(listing.contains("delayTemplate 2 1 0 1000 10 2000 3"));
    assert!(listing.contains("edgeTemplate false 26 15 3"));
    h.jitter = 11;
    assert!(analyze(&p, &h)
        .require()
        .unwrap_err()
        .contains("clock limit"));
    assert_eq!(capacity(&p, &h), 0);
    assert!(words(&p, &h).is_err());
    assert!(lean(&p, &h).is_err());
}

#[test]
fn invalid_blocks_are_rejected_before_timing() {
    for src in [
        SOURCE.replace("clock jitter 10", ""),
        SOURCE.replace("clock jitter 10", "clock jitter 10\nclock jitter 10"),
        SOURCE.replace("clock jitter 10", "clock jitter 180"),
        SOURCE.replace(
            "input present",
            "input x : bool at 30\nclock jitter 4\ninput present",
        ),
        SOURCE.replace("for 2000", "for 0"),
        SOURCE.replace("for 2000", "for 2147483647"),
        SOURCE.replace("for 2000", "for -1"),
        SOURCE.replace("= present for", "= 1 for"),
        SOURCE.replace("rise began = stable", "rise began = 0"),
        SOURCE.replace(
            "fall ended = stable",
            "fall ended = stable\nrequires stable",
        ),
        SOURCE.replace("fall ended = stable", "fall stable = stable"),
        SOURCE.replace("= stable\nfall", "= __stable_count\nfall"),
    ] {
        assert!(compile(&src).is_err(), "{src}");
    }
    assert!(compile(&SOURCE.replace("for 2000", "for 2147482990")).is_ok());
    let mut src=String::from("task Full period 1000 deadline 1000 fresh 1000\nclock jitter 0\ninput x : bool at 0\noutput y : bool at 0 fallback false\nwrite y = x\n");
    for i in 0..14 {
        src.push_str(&format!("rise r{i} = x\n"));
    }
    assert_eq!(compile(&src).unwrap().states.len(), 14);
    src.push_str("rise extra = x\n");
    assert!(compile(&src).unwrap_err().contains("14 cells"));
    assert!(compile(&SOURCE.replace(
        "delay stable",
        &format!("{}delay stable", "assert true\n".repeat(115))
    ))
    .unwrap_err()
    .contains("256 instructions"));
}

#[test]
fn independent_blocks_keep_separate_origins() {
    let src = "task Pulse period 10 deadline 10 fresh 10
clock jitter 2
input x : bool at 0
output a : bool at 0 fallback false
output b : bool at 1 fallback false
output c : bool at 2 fallback false
delay p = x for 10
delay q = !x for 1
rise r = p || q
write a = p
write b = q
write c = r";
    let p = compile(src).unwrap();
    let t = p.task(1);
    let mut vm = Machine::new(&t);
    for (k, (x, u, y)) in [
        (1, 2, [0; 3]),
        (1, 1, [0; 3]),
        (1, 0, [1, 0, 1]),
        (0, 2, [0; 3]),
        (0, 1, [0, 1, 1]),
        (0, 2, [0, 1, 0]),
        (1, 2, [0; 3]),
        (1, 2, [1, 0, 1]),
    ]
    .into_iter()
    .enumerate()
    {
        assert_eq!(scan(&mut vm, &t, stamp(k as u32, u), u, x), (Fault::Ok, y));
    }
}

#[test]
fn reaction_budget_can_bind_when_per_scan_deadline_has_slack() {
    let p = compile(SOURCE).unwrap();
    let mut h = Profile::parse(HOST).unwrap();
    let display = analyze(&p, &h).display(&p, &h);
    assert!(display.contains("3115 us / 3115 us"));
    assert!(display.contains("first offset 1 us, intervening 0 us, job +3 offset 10 us"));
    let bad = compile(&SOURCE.replace("within 3115", "within 3114")).unwrap();
    assert_eq!(capacity(&bad, &h), 42);
    assert!(analyze(&bad, &h)
        .require()
        .unwrap_err()
        .contains("exceeds within 3114"));
    assert!(clockwing_lang::wasm(&bad, &h).is_err());
    assert!(clockwing_lang::place(&[(bad, h.clone())]).is_err());
    assert_eq!(
        clockwing_lang::place(&[(p, h.clone())]).unwrap().ceiling,
        43
    );
    let relaxed = compile(&SOURCE.replace(" within 3115", "")).unwrap();
    assert_eq!(capacity(&relaxed, &h), 65);
    h.jitter = 0;
    let r = analyze(&relaxed, &h);
    assert!(r.display(&relaxed, &h).contains("2106 us"));
    assert!(compile(&SOURCE.replace("within 3115", "within 0")).is_err());
    assert!(
        compile(&SOURCE.replace("fall ended = stable", "fall ended = stable within 20")).is_err()
    );
}

#[test]
fn delay_and_host_offset_bounds_are_distinct_at_every_small_period_boundary() {
    // Enumerate all first offsets and final offsets independently. Force all
    // earlier samples as early as possible, then try each first passing job.
    for p in 2u32..=12 {
        for j in 0..p {
            for d in 1..=4 * p {
                let mut peak = 0;
                for u0 in 0..=j {
                    for k in 1..=6 {
                        for un in 0..=j {
                            let prior = (k - 1) * p;
                            if prior < d + u0 && d + u0 <= k * p + un {
                                peak = peak.max(k * p + un - u0);
                            }
                        }
                    }
                }
                let src = SOURCE
                    .replace(
                        "1000 deadline 180 fresh 150",
                        &format!("{p} deadline {p} fresh {p}"),
                    )
                    .replace("jitter 10", &format!("jitter {}", p - 1))
                    .replace("for 2000", &format!("for {d}"));
                let model = compile(&src).unwrap();
                let mut h = Profile::parse(HOST).unwrap();
                h.jitter = j;
                // The illustrative host cost is deliberately larger than the
                // period here. This only tests the offset calculation.
                let report = analyze(&model, &h);
                assert!(
                    report
                        .display(&model, &h)
                        .contains(&format!("handoff · {} us /", peak + 106)),
                    "{p} {j} {d}"
                );
            }
        }
    }
}

#[test]
fn bound_tasks_enforce_the_profile_even_when_the_language_and_deadline_have_slack() {
    let p = compile(&SOURCE.replace("clock jitter 10", "clock jitter 20")).unwrap();
    let h = Profile::parse(HOST).unwrap();
    let t = p.bind(&h).unwrap();
    assert_eq!(
        t.clock,
        Some(ClockBudget {
            jitter: 10,
            work: 106
        })
    );
    let image = words(&p, &h).unwrap();
    assert_eq!(&image[7..11], &[13, 10, 20, 106]);
    let expanded = image::Object::<43>::expand(&image);
    for task in [&t, &expanded.task()] {
        let mut vm = Machine::new(task);
        assert_eq!(scan(&mut vm, task, stamp(0, 10), 106, 1).0, Fault::Ok);
        assert_eq!(scan(&mut vm, task, stamp(1, 11), 106, 1).0, Fault::Clock);
        assert_eq!(vm.state(), &task.initial);
        for u in 0..=10 {
            assert_eq!(scan(&mut vm, task, stamp(0, u), 96 + u, 1).0, Fault::Ok);
            assert_eq!(scan(&mut vm, task, stamp(1, u), 97 + u, 1).0, Fault::Late);
            assert_eq!(vm.state(), &task.initial);
        }
        let last = Stamp {
            age: 44,
            ..stamp(0, 10)
        };
        assert_eq!(scan(&mut vm, task, last, 106, 1).0, Fault::Ok);
        let expired = Stamp {
            age: 45,
            ..stamp(1, 10)
        };
        assert_eq!(scan(&mut vm, task, expired, 106, 1).0, Fault::Stale);
        assert_eq!(vm.state(), &task.initial);
    }
}

#[test]
fn bound_work_is_an_unsigned_time_even_above_the_i32_limit() {
    let p = compile(
        "task Big period 4294967295 deadline 4294967295 fresh 4294967295
clock jitter 1
input x : bool at 0
output y : bool at 0 fallback false
write y = x",
    )
    .unwrap();
    let mut h = Profile::parse(HOST).unwrap();
    h.fixed = 3_000_000_000;
    h.jitter = 1;
    let data = words(&p, &h).unwrap();
    assert_eq!(data[10], 3_000_000_016);
    let obj = image::Object::<3>::expand(&data);
    let task = obj.task();
    let mut vm = Machine::new(&task);
    assert_eq!(
        scan(&mut vm, &task, stamp(0, 1), 3_000_000_007, 1).0,
        Fault::Ok
    );
    assert_eq!(
        scan(&mut vm, &task, stamp(1, 1), 3_000_000_008, 1).0,
        Fault::Late
    );
    assert_eq!(
        scan(&mut vm, &task, stamp(2, 0), u32::MAX, 1).0,
        Fault::Late
    );
}
