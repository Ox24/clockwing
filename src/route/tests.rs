use super::model::*;
use super::*;
use std::path::Path;

fn small(period: i64, phase: i64, error: i64, jitter: i64) -> Clock {
    Clock {
        period,
        phase,
        error,
        jitter,
        response: jitter + 1,
        fresh: 1000,
        depth: Some(0),
        history: None,
    }
}

#[test]
fn arrival_ties_are_visible_and_overwrites_strict() {
    let a = small(10, 0, 0, 0);
    let b = small(10, 0, 0, 0);
    let wire = Wire { min: 2, max: 3 };
    // Sender 0 can arrive as late as 4, sender 1 as early as 12.
    for (t, k, arrival, overwrite) in [(3, -1, 9, -2), (4, 0, 0, 7), (11, 0, 7, 0), (12, 0, 8, -1)]
    {
        let s = select(a, b, wire, t);
        assert_eq!(
            (s.index, s.arrival_slack, s.overwrite_slack),
            (k, arrival, overwrite)
        );
    }
}

#[test]
fn every_small_pair_matches_explicit_arrivals() {
    let mut cases = 0;
    for p in 4..=9 {
        for q in 4..=9 {
            for phase in 0..p {
                for offset in 0..q {
                    for (sa, sb, ja, jb, early, late) in [
                        (0, 0, 0, 0, 0, 0),
                        (0, 1, 1, 1, 0, 1),
                        (1, 0, 0, 1, 3, 7),
                        (1, 1, 1, 0, 6, 6),
                    ] {
                        let a = small(p, phase, sa, ja);
                        let b = small(q, offset, sb, jb);
                        let w = Wire {
                            min: early,
                            max: late,
                        };
                        let mut stable = true;
                        let mut age = 0;
                        // More than one hyperperiod, including reads before time zero.
                        for job in -p..=p {
                            let t = b.release(job);
                            let possible = (-40..=40)
                                .rev()
                                .find(|&k| a.release(k) - sa + early <= t + sb + jb)
                                .unwrap();
                            let guaranteed = (-40..=40)
                                .rev()
                                .find(|&k| a.release(k) + sa + a.response + late <= t - sb)
                                .unwrap();
                            if guaranteed != possible {
                                stable = false
                            }
                            age = age.max(t + sb + b.response - a.release(guaranteed) + sa);
                        }
                        let pair = [a, b];
                        let report = analyze_line(&pair, &[w], &calendar(&pair).unwrap());
                        assert_eq!(report.is_ok(), stable, "{pair:?}, {w:?}");
                        if let Ok(rows) = report {
                            assert_eq!(rows[0].worst_age, age);
                        }
                        cases += 1;
                    }
                }
            }
        }
    }
    assert_eq!(cases, 6084);
}

fn fixture() -> Route {
    Route::parse(Path::new("networks/cooling.route")).unwrap()
}

#[test]
fn exact_age_bound_and_one_tick_violation() {
    let r = fixture();
    let mut c = r.clocks();
    let h = calendar(&c).unwrap();
    c[2].fresh = 922;
    let summary = analyze_line(&c, &r.wires, &h).unwrap();
    assert_eq!(summary[1].worst_age, 922);
    assert_eq!(summary[1].separate_age, 1172);
    assert_eq!(summary[1].witness, [1, 1, 1]);
    c[2].fresh -= 1;
    assert!(matches!(
        analyze_line(&c, &r.wires, &h),
        Err(Failure::Stale(2, _))
    ));
    c[1].phase = 164;
    c[2].phase = 298;
    assert_eq!(analyze_line(&c, &r.wires, &h).unwrap()[1].worst_age, 810);
}

#[test]
fn startup_has_no_prior_frame_and_missing_frame_invalidates_its_consumers() {
    let mut r = fixture();
    let data = include_str!("../../networks/temperatures.trace");
    let csv = replay::replay(&r, data).unwrap();
    assert!(csv.contains("Filter,8,6200,12,11,-,-,-,Sequence,0,0"));
    assert!(csv.contains("Fan,6,6410,8,8,-,-,-,Invalid,1,0"));
    assert!(csv.contains("Fan,7,7410,9,9,13,922,922,Ok,0,0"));
    r.nodes[1].clock.phase = 700;
    r.nodes[2].clock.phase = 50;
    let csv = replay::replay(&r, "300\n350").unwrap();
    assert!(csv.contains("Fan,0,50,-2,-,-,-,-,Invalid,1,0"));
    assert!(replay::replay(&r, "1 lost Wrong").is_err());
    assert!(replay::replay(&r, "# none").is_err());
}

#[test]
fn large_periods_and_resource_limits_do_not_wrap() {
    let large = small(4_294_967_291, 0, 0, 0);
    let other = small(4_294_967_279, 0, 0, 0);
    assert!(calendar(&[large, other])
        .unwrap_err()
        .starts_with("INCONCLUSIVE"));
    let same = calendar(&[large, large]).unwrap();
    assert_eq!(same, vec![(large.period, 1)]);
    let mut r = fixture();
    r.nodes[1].clock = large;
    r.nodes[2].clock = large;
    assert!(sweep(&r, &[(1, 1), (1, 1)])
        .unwrap_err()
        .starts_with("INCONCLUSIVE"));
    assert!(sweep(&fixture(), &[(500, 1), (1, 1000)]).is_err());
}

#[test]
fn feedback_is_distinct_from_a_finite_delay_line() {
    use crate::compile;
    let r = fixture();
    assert_eq!(
        r.nodes.iter().map(|n| n.clock.depth).collect::<Vec<_>>(),
        [Some(0), Some(1), Some(0)]
    );
    let source = "task Delay period 400 deadline 250 fresh 150
input x : bool at 0
state a : bool = false
state b : bool = false
output y : bool at 0 fallback false
next a = x
next b = a
write y = select(x, b, a)
";
    assert_eq!(history::depth(&compile(source).unwrap()), Some(2));
    let feedback = source.replace("next a = x", "next a = b || x");
    assert_eq!(history::depth(&compile(&feedback).unwrap()), None);
    let unrelated = feedback.replace("select(x, b, a)", "x");
    assert_eq!(history::depth(&compile(&unrelated).unwrap()), Some(0));
    let mut sixteen=String::from("task Full period 1000 deadline 1000 fresh 1000\ninput x : bool at 0\noutput y : bool at 0 fallback false\n");
    for i in 0..16 {
        sixteen.push_str(&format!("state a{i} : bool = false\n"));
    }
    sixteen.push_str("next a0 = x\n");
    for i in 1..16 {
        sixteen.push_str(&format!("next a{i} = a{}\n", i - 1));
    }
    sixteen.push_str("write y = a15\n");
    assert_eq!(history::depth(&compile(&sixteen).unwrap()), Some(16));
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let route="node examples/level.cw profiles/local.host 2\nwire 2 4\nnode networks/filter.cw networks/filter.host 2 history 6000";
    assert!(Route::from_source(root, route)
        .err()
        .unwrap()
        .contains("feedback"));
}

#[test]
fn history_and_current_sample_are_different_admission_conditions() {
    let r = fixture();
    let mut clocks = r.clocks();
    let h = calendar(&clocks).unwrap();
    let summary = analyze_line(&clocks, &r.wires, &h).unwrap();
    assert_eq!(summary[0].history, Some((1214, 0)));
    assert_eq!(summary[1].history, Some((1922, 2)));
    clocks[2].history = Some(1921);
    assert!(matches!(
        analyze_line(&clocks, &r.wires, &h),
        Err(Failure::History(2, _))
    ));
    clocks[2].history = Some(1922);
    assert!(analyze_line(&clocks, &r.wires, &h).is_ok());
    clocks[0].depth = Some(1);
    clocks[1].history = None;
    clocks[2].history = None;
    let summary = analyze_line(&clocks, &r.wires, &h).unwrap();
    assert_eq!(summary[1].history, Some((2422, 2)));
    clocks[0].depth = None;
    assert_eq!(
        analyze_line(&clocks, &r.wires, &h).unwrap()[1].history,
        None
    );
}

#[test]
fn malformed_links_and_incompatible_widths_fail_before_simulation() {
    let inputs = [
        ("wire 0 1\n", "expected alternating"),
        ("node sensor.cw sensor.host 3\nwire 1 0\n", "reversed"),
        ("node sensor.cw sensor.host 250\n", "overlap"),
        (
            "node sensor.cw sensor.host 3\nwire 1 2\nnode sensor.cw sensor.host 3",
            "duplicate task",
        ),
        (
            "node fan.cw fan.host 3\nwire 1 2\nnode filter.cw filter.host 3",
            "incompatible",
        ),
        ("node sensor.cw sensor.host 3\nwire 1 2\n", "expected 2"),
    ];
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("networks");
    for (src, error) in inputs {
        let result = Route::from_source(&root, src);
        assert!(result.err().is_some_and(|s| s.contains(error)), "{src}");
    }
}

#[test]
fn consumer_clock_tracks_local_ticks_even_when_sender_skips_or_repeats() {
    use crate::compile;
    let mut r = fixture();
    let data = include_str!("../../networks/temperatures.trace");
    let clean = data.replace("lost Probe", "");
    let base = replay::replay(&r, &clean).unwrap();
    let dropped = replay::replay(&r, data).unwrap();
    // Changing only the clock contract keeps this replay's chosen data and
    // budgets fixed. Sender indices include jumps by two at the filter.
    for (n, src) in [
        include_str!("../../networks/sensor.cw"),
        include_str!("../../networks/filter.cw"),
        include_str!("../../networks/fan.cw"),
    ]
    .into_iter()
    .enumerate()
    {
        r.nodes[n].program =
            compile(&src.replacen("input ", "clock jitter 10\ninput ", 1)).unwrap();
    }
    assert_eq!(replay::replay(&r, &clean).unwrap(), base);
    assert_eq!(replay::replay(&r, data).unwrap(), dropped);
    r.nodes.truncate(2);
    r.wires.truncate(1);
    r.nodes[1].clock.period = 250;
    let repeated = replay::replay(&r, &"550\n".repeat(12)).unwrap();
    assert!(repeated.contains("Filter,0,200,0,0,"));
    assert!(repeated.contains("Filter,1,450,0,0,"));
    assert!(!repeated.contains("Sequence"));
    let edge="task Edge period 500 deadline 200 fresh 120\nclock jitter 10\ninput x : bool at 0\noutput y : bool at 0 fallback false\nrise e = x\nwrite y = e";
    assert_eq!(history::depth(&compile(edge).unwrap()), Some(1));
    assert_eq!(
        history::depth(&compile(include_str!("../../timed/settle.cw")).unwrap()),
        Some(4)
    );
}

#[test]
fn timer_history_is_finite_but_ordinary_feedback_stays_inconclusive() {
    use crate::compile;
    let r = Route::parse(Path::new("timed/warm.route")).unwrap();
    let mut c = r.clocks();
    let h = calendar(&c).unwrap();
    assert_eq!(c[1].depth, Some(3));
    c[1].history = Some(3256);
    let s = analyze_line(&c, &r.wires, &h).unwrap();
    assert_eq!(s[0].worst_age, 256);
    assert_eq!(s[0].history, Some((3256, 0)));
    c[1].history = Some(3255);
    assert!(matches!(
        analyze_line(&c, &r.wires, &h),
        Err(Failure::History(1, _))
    ));
    let csv = replay::replay(&r, include_str!("../../timed/warm-source.trace")).unwrap();
    assert!(csv.contains("Warm,7,7200,14,13,-,-,-,Sequence,0,0"));
    assert!(csv.contains("Warm,10,10200,20,20,20,256,256,Ok,1,0"));
    let example = "task Chain period 1000 deadline 600 fresh 650
clock jitter 25
input sample : bool at 0
output qualified : bool at 0 fallback false
state held : bool = false
delay warm = sample for 1000 within 2400
delay ready = warm for 2500 within 3300
rise began = ready
next held = began
write qualified = held || sample";
    let p = compile(example).unwrap();
    assert_eq!(history::depth(&p), Some(2 + 3 + 1 + 1));
    let feedback = example.replace("warm = sample", "warm = held || sample");
    assert_eq!(history::depth(&compile(&feedback).unwrap()), None);
    let reset = feedback.replace("held || sample", "sample");
    assert_eq!(history::depth(&compile(&reset).unwrap()), Some(0));
    let unrelated = feedback.replace("qualified = held || sample", "qualified = sample");
    assert_eq!(history::depth(&compile(&unrelated).unwrap()), Some(0));
}

#[test]
fn lineage_keeps_different_old_inputs_even_when_the_latest_packet_matches() {
    let route = Route::parse(Path::new("projects/trend/trend.route")).unwrap();
    let first = include_str!("../../projects/trend/first.trace");
    let second = include_str!("../../projects/trend/second.trace");
    let mut ages = Vec::new();
    for (input, decision) in [(first, 3), (second, 2)] {
        let trace = replay::trace(&route, input, true).unwrap();
        let plain = replay::replay(&route, input).unwrap();
        assert_eq!(trace.lines().count(), plain.lines().count());
        for (prior, extended) in plain.lines().zip(trace.lines()) {
            assert_eq!(
                prior,
                extended.split(',').take(11).collect::<Vec<_>>().join(",")
            );
        }
        let last = trace.lines().last().unwrap();
        assert_eq!(
            last,
            format!("classify,2,2410,2,2,3,978,978,Ok,{decision},0,2423,2515,1,3,1978,978")
        );
        ages.push(last.split(',').skip(11).collect::<Vec<_>>().join(","));
        assert!(trace.contains("difference,0,200,0,0,0,216,216,Ok,15,0,213,253,0,0,216,216"));
    }
    assert_eq!(ages[0], ages[1]);
}

#[test]
fn fault_drops_retained_samples_before_the_next_accepted_value() {
    let route = Route::parse(Path::new("projects/trend/trend.route")).unwrap();
    let trace = replay::trace(
        &route,
        include_str!("../../projects/trend/lost.trace"),
        true,
    )
    .unwrap();
    for row in trace.lines().skip(1) {
        let data = row.split(',').collect::<Vec<_>>();
        assert_eq!(data.len(), 17);
        if data[8] != "Ok" {
            assert_eq!(&data[13..], ["-"; 4]);
        }
    }
    assert!(trace.contains("classify,3,3410,4,4,-,-,-,Invalid,0,0,3423,3515,-,-,-,-"));
    assert!(trace.contains("classify,4,4410,5,5,7,978,978,Ok,3,0,4423,4515,7,7,978,978"));
    assert!(trace.contains("classify,5,5410,6,6,9,978,978,Ok,3,0,5423,5515,7,9,1978,978"));
}

#[test]
fn constants_are_unlabelled_and_feedback_can_keep_the_first_input() {
    use super::lineage::{Sources, Tracker};
    use crate::{compile, core::Fault};
    let text = "fn blend(x:bool)->bool {
        state seen:bool = false;
        seen = seen || x;
        return seen;
    }
    entry blend every 500us deadline 150us fallback false;";
    let p = compile(text).unwrap();
    let constant = compile(&text.replace("return seen;", "return false;")).unwrap();
    let delay = compile(
        &text
            .replace("seen = seen || x;", "let y = seen; seen = x;")
            .replace("return seen;", "return y;"),
    )
    .unwrap();
    for status in [
        Fault::Invalid,
        Fault::Sequence,
        Fault::Input,
        Fault::Arithmetic,
        Fault::Assertion,
        Fault::Clock,
        Fault::Late,
        Fault::Stale,
        Fault::Precondition,
        Fault::Postcondition,
    ] {
        let mut history = Tracker::default();
        for j in 0..24 {
            assert_eq!(
                history
                    .observe(&p, Sources::sample(j), Fault::Ok)
                    .endpoints(),
                Some((0, j))
            );
        }
        assert_eq!(
            history.observe(&p, Sources::sample(24), status).endpoints(),
            None
        );
        assert_eq!(
            history
                .observe(&p, Sources::sample(25), Fault::Ok)
                .endpoints(),
            Some((25, 25))
        );
    }
    let mut tracker = Tracker::default();
    assert_eq!(
        tracker
            .observe(&delay, Sources::sample(5), Fault::Ok)
            .endpoints(),
        None
    );
    assert_eq!(
        tracker
            .observe(&delay, Sources::sample(7), Fault::Ok)
            .endpoints(),
        Some((5, 5))
    );
    assert_eq!(
        tracker
            .observe(&constant, Sources::sample(9), Fault::Ok)
            .endpoints(),
        None
    );
}

#[test]
fn the_selector_and_both_alternatives_contribute_to_the_structural_envelope() {
    use super::lineage::{Sources, Tracker};
    use crate::{compile, core::Fault};
    let p = compile(
        "fn choose(x:bool)->bool {
        state older:bool = false;
        state previous:bool = false;
        let result_bit = if older { x } else { previous };
        older = previous;
        previous = x;
        return result_bit;
    }
    entry choose every 1ms deadline 300us fallback false;",
    )
    .unwrap();
    let mut tracker = Tracker::default();
    for n in 0..10 {
        let bounds = tracker
            .observe(&p, Sources::sample(n * 4), Fault::Ok)
            .endpoints();
        assert_eq!(bounds, Some((((n - 2) * 4).max(0), n * 4)));
    }
}
