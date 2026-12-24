use clockwing_lang::*;

#[test]
fn two_background_reservations() {
    let mut tasks = vec![
        (
            compile(include_str!("../examples/diverter.cw")).unwrap(),
            Profile::parse(include_str!("../profiles/pac.host")).unwrap(),
        ),
        (
            compile(include_str!("../examples/thermal.cw")).unwrap(),
            Profile::parse(include_str!("../profiles/thermal-slot.host")).unwrap(),
        ),
        (
            compile(include_str!("../examples/level.cw")).unwrap(),
            Profile::parse(include_str!("../profiles/level-slot.host")).unwrap(),
        ),
    ];
    assert!(schedule(&tasks).is_err());
    assert_eq!(
        place(&tasks).unwrap(),
        Placement {
            phase: 208,
            ceiling: 41,
            phase_at_ceiling: 208
        }
    );
    tasks[0].1.phase = 208;
    schedule(&tasks).unwrap();
    assert_eq!(place(&tasks[..1]).unwrap().ceiling, 70);
    tasks[0].1.step = 7;
    assert!(place(&tasks).is_err());
}

#[test]
fn placement_matches_full_period_search() {
    let task="task T period 20 deadline 20 fresh 20\noutput y : bool at 0 fallback false\nwrite y = true";
    let local = "jitter 0\nfixed 1\nstep 1\ncommit 1\nmemory 1280\nphase 0\nskew 0";
    let mut tasks = vec![
        (compile(task).unwrap(), Profile::parse(local).unwrap()),
        (compile(task).unwrap(), Profile::parse(local).unwrap()),
    ];
    for period in 5..=22 {
        tasks[0].0.period = period;
        tasks[0].0.deadline = period;
        tasks[0].0.fresh = period;
        for peer in [period, 2 * period, 10, 12, 15, 20] {
            tasks[1].0.period = peer;
            tasks[1].0.deadline = peer;
            for a in 0..peer {
                tasks[1].1.phase = a;
                let fit = |n: u32| {
                    (0..period).find(|&x| {
                        let mut t = x;
                        while t < period * peer {
                            if (t..t + 2 + n).any(|v| (v + peer - a) % peer < 4) {
                                return false;
                            }
                            t += period;
                        }
                        true
                    })
                };
                let guess = place(&tasks);
                if let Some(phase) = fit(2) {
                    let ceiling = (2..=period - 2).rev().find(|&n| fit(n).is_some()).unwrap();
                    assert_eq!(
                        guess.unwrap(),
                        Placement {
                            phase,
                            ceiling: ceiling as usize,
                            phase_at_ceiling: fit(ceiling).unwrap()
                        }
                    );
                } else {
                    assert!(guess.is_err());
                }
            }
        }
    }
}

#[test]
fn arithmetic_matches_two_hyperperiods() {
    for ta in 2..=10 {
        for tb in 2..=10 {
            for pa in 0..ta {
                for pb in 0..tb {
                    for ra in [1, ta / 2, ta] {
                        for rb in [1, tb / 2, tb] {
                            let horizon = 2 * ta * tb;
                            let occupied = |t: u32, period: u32, start: u32, len: u32| {
                                (t + period - start) % period < len
                            };
                            let overlaps = (0..horizon)
                                .any(|t| occupied(t, ta, pa, ra) && occupied(t, tb, pb, rb));
                            let g = separation((ta, pa, ra), (tb, pb, rb)).unwrap();
                            assert_eq!(g < 0, overlaps);
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn collision_after_first_frame_and_touching_edges() {
    assert_eq!(separation((10, 0, 2), (15, 6, 2)), Some(-1));
    assert_eq!(separation((10, 0, 2), (15, 7, 3)), Some(0));
    assert_eq!(separation((0, 0, 1), (3, 2, 1)), None);
}
