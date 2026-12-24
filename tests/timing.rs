use clockwing_lang::*;
const SRC: &str = include_str!("../examples/diverter.cw");
const PAC: &str = include_str!("../profiles/pac.host");
const LOCAL: &str = include_str!("../profiles/local.host");
#[test]
fn local_periodic_data_and_invocation_arguments_have_different_ages() {
    let source = include_str!("../programs/maximum.cw");
    let host = Profile::parse(&LOCAL.replace("memory 1536", "memory 1280")).unwrap();
    for (policy, minimum_age) in [("", 94), ("sporadic 1ms ", 94), ("every 1ms ", 84)] {
        for deadline in [93, 94, 95] {
            for age in [83, 84, 85, 93, 94, 95] {
                let entry = format!("{policy}deadline {deadline}us fresh {age}us");
                let p = compile(&source.replace("deadline 120us", &entry)).unwrap();
                let report = analyze(&p, &host);
                let ok = deadline >= 94 && age >= minimum_age;
                assert_eq!((report.cost, report.response), (84, 94));
                assert_eq!(report.require().is_ok(), ok, "{entry}");
                assert_eq!(capacity(&p, &host) >= 32, ok, "{entry}");
                assert_eq!(wasm(&p, &host).is_ok(), ok, "{entry}");
            }
        }
    }
}

#[test]
fn malformed_hosts() {
    for h in [
        PAC.replace("jitter", "unknown"),
        PAC.replace("fixed 10", "fixed 0"),
        PAC.replace("step 2", "step 0"),
        PAC.replace("commit 10", ""),
        PAC.replace("axis", "eye"),
        PAC.replace("42     100", "101     100"),
        PAC.replace("memory 1536", "memory -1"),
        PAC.to_string() + "step 2",
        LOCAL.replace("skew 0", "skew 1"),
    ] {
        assert!(Profile::parse(&h).is_err(), "{h}");
    }
}
#[test]
fn static_rejections_block_execution_and_emission() {
    let p = compile(SRC).unwrap();
    for h in [
        PAC.replace("memory 1536", "memory 1279"),
        PAC.replace("step 2", "step 4294967295"),
        PAC.replace("phase 180", "phase 1000"),
        PAC.replace("skew 15", "skew 104"),
        PAC.replace("phase 180", "phase 114"),
        PAC.replace("phase 180", "phase 292"),
    ] {
        let h = Profile::parse(&h).unwrap();
        assert!(!analyze(&p, &h).errors.is_empty());
        assert!(rust(&p, &h).is_err());
        assert!(lean(&p, &h).is_err());
        assert!(replay(&p, &h, "0 0 1 0 0 1 0 0 1").is_err());
    }
    for bad in ["deadline 0", "deadline 1001"] {
        assert!(compile(&SRC.replace("deadline 180", bad)).is_err());
    }
    let q = compile(&SRC.replace("fresh 420", "fresh 53")).unwrap();
    assert!(analyze(&q, &Profile::parse(LOCAL).unwrap())
        .require()
        .is_err());
}
#[test]
fn two_link_certificate() {
    let p = compile(SRC).unwrap();
    let mut h = Profile::parse(PAC).unwrap();
    let r = analyze(&p, &h);
    assert_eq!((r.cost, r.response), (54, 74));
    let w = r.window.unwrap();
    assert_eq!(w.band(1000, 15), (115, 291));
    assert_eq!(w.best(1000), (203, 103));
    for x in [115, 291] {
        h.phase = x;
        analyze(&p, &h).require().unwrap();
    }
    h.phase = 203;
    h.skew = 103;
    analyze(&p, &h).require().unwrap();
    h.skew = 104;
    assert!(analyze(&p, &h).require().is_err());
}

#[test]
fn event_grid_against_inequalities() {
    let mut p = compile(
        "task A period 9 deadline 9 fresh 9\noutput y : bool at 0 fallback false\nwrite y = true",
    )
    .unwrap();
    let mut h = Profile::parse(
        "jitter 0\nfixed 1\nstep 1\ncommit 1\nmemory 1280\nphase 0\nskew 0\nlink a 0 0 1",
    )
    .unwrap();
    for t in 5..=8 {
        p.period = t;
        p.deadline = t;
        for f in [5, 8, 13] {
            p.fresh = f;
            for epoch in -4..=2 {
                h.links[0].epoch = epoch;
                for j in 0..=1 {
                    h.jitter = j;
                    for early in 0..=2 {
                        h.links[0].earliest = early;
                        for late in early..=3 {
                            h.links[0].latest = late;
                            let w = analyze(&p, &h).window.unwrap();
                            let (pick, best) = w.best(t);
                            for r in 0..=2 {
                                h.skew = r;
                                let mut some = false;
                                for x in 0..t {
                                    h.phase = x;
                                    let good = events(t as i64, f as i64, &h);
                                    assert_eq!(
                                        analyze(&p, &h).require().is_ok(),
                                        good,
                                        "t={t} f={f} {h:?}"
                                    );
                                    some |= good;
                                    if x as i64 == pick {
                                        assert_eq!(good, best >= r as i64);
                                    }
                                }
                                assert_eq!(some, best >= r as i64);
                            }
                        }
                    }
                }
            }
        }
    }
}

fn events(t: i64, f: i64, h: &Profile) -> bool {
    let l = &h.links[0];
    for skew in -(h.skew as i64)..=h.skew as i64 {
        let stamp = l.epoch + skew;
        for a in l.earliest..=l.latest {
            for b in l.earliest..=l.latest {
                for jitter in 0..=h.jitter {
                    let read = (h.phase + jitter) as i64;
                    for work in 0..=4 {
                        if read < stamp + a || read >= stamp + t + b || read + work > stamp + f {
                            return false;
                        }
                    }
                }
            }
        }
    }
    true
}
