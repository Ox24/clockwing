use clockwing_lang::{
    compile,
    refine::{certificate, offer, price, quoted, Bounds, Offer, Quote},
    wasm, Profile,
};
const DIV: &str = include_str!("../examples/diverter.cw");
const PAC: &str = include_str!("../profiles/pac.host");
const LOCAL: &str = include_str!("../profiles/local.host");

#[test]
fn observed_and_structural_costs() {
    for (src, h, (a, d, n)) in [
        (DIV, PAC, (116, 58, 167)),
        (
            include_str!("../examples/envelope.cw"),
            LOCAL,
            (121, 54, 169),
        ),
        (include_str!("../examples/level.cw"), LOCAL, (120, 54, 168)),
        (include_str!("../examples/limit.cw"), LOCAL, (126, 50, 171)),
        (include_str!("../examples/thermal.cw"), LOCAL, (86, 54, 134)),
        (
            include_str!("../networks/sensor.cw"),
            include_str!("../networks/sensor.host"),
            (52, 50, 97),
        ),
        (
            include_str!("../networks/filter.cw"),
            include_str!("../networks/filter.host"),
            (99, 54, 147),
        ),
        (
            include_str!("../networks/fan.cw"),
            include_str!("../networks/fan.host"),
            (64, 50, 109),
        ),
        (include_str!("../timed/settle.cw"), LOCAL, (277, 90, 360)),
        (
            include_str!("../timed/warm.cw"),
            include_str!("../timed/warm.host"),
            (224, 74, 291),
        ),
    ] {
        let p = compile(src).unwrap();
        let host = Profile::parse(h).unwrap();
        let b = Bounds::new(&p, &host).unwrap();
        assert_eq!((b.begin, b.structural_finish, b.paired), (a, d, n));
        assert_eq!(b.reachable_begin, b.normal);
        assert!(b.try_witness);
        assert_eq!(b.reachable_begin + b.finish, n);
        assert!(b.finish < b.structural_finish);
        assert_eq!(b.finish, b.commit.max(b.stale));
        assert!(b.reset < b.finish);
        assert!(!b.summary(false).contains("exact maximum"));
    }
}

#[test]
fn before_and_after_the_sample_are_separate_admission_tests() {
    let p = compile(DIV).unwrap();
    let h = Profile::parse(PAC).unwrap();
    let a = offer(&["3", "2", "8000", "3300"]).unwrap();
    let q = a.quote(&p, &h).unwrap();
    assert_eq!(
        q,
        Quote {
            front: 148,
            back: 67,
            all: 215,
            front_ns: 36000,
            back_ns: 6700,
            ceiling: 100
        }
    );
    assert_eq!(
        Offer {
            puts: 128,
            gets: 128,
            ..a
        }
        .quote(&p, &h)
        .unwrap()
        .all,
        2471
    );
    assert!(price(&p, &h, &["3", "2", "8000", "3300", "100"])
        .unwrap()
        .contains("publication slack 0 ns"));
    let e = price(&p, &h, &["3", "2", "8000", "3300", "101"]).unwrap_err();
    assert!(e.contains("publication slack -67 ns"));
    assert!(e.contains("33015 ns")); // comfortably below 54,000 ns in total
    let a = Offer { before: 44000, ..a };
    assert_eq!(a.quote(&p, &h).unwrap().ceiling, 0);
    assert!(Offer { before: 44001, ..a }.quote(&p, &h).is_err());
    assert!(Offer { after: 10001, ..a }.quote(&p, &h).is_err());
    for x in [
        "0",
        "-1",
        "1.0",
        "",
        "NaN",
        "18446744073709551616",
        "18446744073709551615",
    ] {
        assert!(price(&p, &h, &["3", "2", "8000", "3300", x]).is_err());
    }
    assert!(offer(&["4294967296", "2", "0", "0"]).is_err());
    assert!(offer(&["1", "0", "2"]).is_err());
    let many = Offer {
        puts: u32::MAX,
        gets: u32::MAX,
        ..a
    };
    assert!(many.quote(&p, &h).unwrap().all > u64::from(u32::MAX));
    let bad = Profile::parse(&PAC.replace("jitter 20", "jitter 180")).unwrap();
    assert!(a.quote(&p, &bad).is_err());
}

#[test]
fn the_quoted_artifact_extends_the_proof_for_the_actual_file() {
    let p = compile(&(DIV.to_owned() + "\n# arbitrary-user-marker -/ #eval 9\n")).unwrap();
    let h = Profile::parse(PAC).unwrap();
    let mut bytes = wasm(&p, &h).unwrap();
    let proof = certificate(&p, &h, &bytes).unwrap();
    let quote = quoted(&p, &h, offer(&["3", "2", "8000", "3300"]).unwrap()).unwrap();
    assert!(quote.starts_with(&proof));
    assert!(quote.contains("⟨3,2,8000,3300⟩ 148 67 215 100"));
    for key in [
        "maximum",
        "service",
        "simultaneous",
        "saturated",
        "artifact",
        "quote",
    ] {
        assert!(quote.contains(&format!("#print axioms {key}")));
    }
    for bad in [
        "arbitrary-user-marker",
        "native_decide",
        "sorryAx",
        "import Clockwing",
    ] {
        assert!(!quote.contains(bad));
    }
    bytes[0] ^= 1;
    let mutant = certificate(&p, &h, &bytes).unwrap();
    assert_ne!(mutant, proof);
    assert!(mutant.contains("[1, 97, 115, 109"));
    assert!(certificate(&p, &h, &[]).is_err());
    assert!(certificate(&p, &h, &vec![0; 65537]).is_err());
}

#[test]
fn an_unavailable_witness_cannot_turn_into_an_exact_claim() {
    let p = compile(
        "task X period 2000 deadline 1000 fresh 1000
input positive : int[1, 1000] at 1
output value : int[-1000, 0] at 117 fallback -1
requires positive == 491
write value = 0 - positive
ensures result(value) < 0",
    )
    .unwrap();
    let h = Profile::parse(LOCAL).unwrap();
    let b = Bounds::new(&p, &h).unwrap();
    let text = certificate(&p, &h, &wasm(&p, &h).unwrap()).unwrap();
    assert!(!b.try_witness);
    assert!(b.summary(true).contains("upper bound"));
    assert!(text.contains("#print axioms service"));
    for claim in [
        "#print axioms maximum",
        "#print axioms simultaneous",
        "#print axioms saturated",
    ] {
        assert!(!text.contains(claim));
    }
}
