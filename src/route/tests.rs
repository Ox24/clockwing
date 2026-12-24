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
    use clockwing_lang::compile;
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
