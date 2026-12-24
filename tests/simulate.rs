use clockwing_lang::{
    compile,
    contract::{candidate, cases},
    simulate, Profile,
};

const SOURCE: &str = include_str!("../programs/motion.cw");
const MAX: &str = include_str!("../programs/maximum.cw");
const HOST: &str = include_str!("../profiles/local.host");
const P: &str = "motion(Point {x: 2, y: -3})";

#[test]
fn assignments_dont_have_to_be_small() {
    let p = compile(MAX).unwrap();
    let xs = "8,-3,5,2";
    assert!(cases(&p, xs).unwrap_err().contains("4,096"));
    for (n, result) in [
        ("8", "program"),
        ("6", "excluded at line 2"),
        ("9", "excluded at line 3"),
    ] {
        assert_eq!(
            candidate(&p, xs, n).unwrap(),
            format!("status\tresult\n{result}\t{n}\n")
        );
    }
    let partial = compile(
        &MAX.lines()
            .filter(|s| !s.contains("any x"))
            .collect::<Vec<_>>()
            .join("\n"),
    )
    .unwrap();
    assert_eq!(
        candidate(&partial, xs, "9").unwrap(),
        "status\tresult\npermitted\t9\n"
    );
    for n in ["", "8,0", "32768", "-32769", "8.0"] {
        assert!(candidate(&p, xs, n).is_err());
    }
    assert!(candidate(&p, "8,-3,2", "9").is_err());
}

#[test]
fn packed_candidate_covers_returns_then_all_state() {
    let p = compile(SOURCE).unwrap();
    let xs = "8,-3,6,2";
    let row = candidate(&p, xs, "2,-5,8,-3").unwrap();
    assert!(row.contains("\nprogram\t2\t-5\t8\t-3\n"), "{row}");
    let missing = candidate(&p, xs, "2,-5").unwrap_err();
    assert!(
        missing.contains("4 candidate") && missing.contains("next"),
        "{missing}"
    );
    let p = compile(include_str!("../programs/packets.cw")).unwrap();
    assert!(candidate(&p, "0,0,1,1,1,1,1", "1,0")
        .unwrap_err()
        .contains("precondition"));
}

#[test]
fn timed_typed_calls_model_the_two_sides_of_the_deadline() {
    let h = Profile::parse(HOST).unwrap();
    let run = simulate(SOURCE, &h, include_str!("../programs/motion.cwr")).unwrap();
    let expected = [
        "Ok · Motion { dx: 8, dy: 3 }",
        "Ok · Motion { dx: 1, dy: -2 }",
        "Ok · Motion { dx: 3, dy: 5 }",
        "Late (fallback, state reset) · Motion { dx: 0, dy: 0 }",
        "Ok · Motion { dx: 5, dy: 6 }",
    ];
    assert_eq!(run.summary.lines().count(), expected.len());
    assert_eq!(run.frames.lines().count(), expected.len());
    for (i, (line, frame)) in run.summary.lines().zip(run.frames.lines()).enumerate() {
        assert_eq!(line, format!("{} · {}", i + 1, expected[i]));
        let fields = frame.split('\t').collect::<Vec<_>>();
        assert_eq!(fields.len(), 10);
        assert_eq!(fields[9], line);
        assert_eq!((fields[7].len(), fields[8].len()), (256, 256));
        assert_eq!(fields[6], if i == 3 { "7" } else { "0" });
    }
    let run = simulate(MAX, &h, "maximum([8, -3, 5, 2])").unwrap();
    let row = run.frames.split('\t').collect::<Vec<_>>();
    assert_eq!(&row[..7], ["0", "0", "1", "0", "10", "84", "0"]);
    assert_eq!(
        row[7],
        format!("08000000fdffffff0500000002000000{}", "0".repeat(224))
    );
    assert_eq!(row[8], format!("08{}", "0".repeat(254)));
}

#[test]
fn fault_priorities_reset_every_private_cell() {
    let h = Profile::parse(HOST).unwrap();
    for (stamp, kind) in [
        ("1 2 0 42 100 0", "Invalid"),
        ("1 2 1 0 100 0", "Sequence"),
        ("1 1 1 0 10 9", "Clock"),
        ("1 1 1 0 10 4294967295", "Late"),
        ("1 1 1 4294967295 10 40", "Stale"),
    ] {
        let run = simulate(SOURCE, &h, &format!("{P}\n{stamp} | {P}\n{P}")).unwrap();
        assert!(
            run.summary
                .contains(&format!("2 · {kind} (fallback, state reset)")),
            "{kind}"
        );
        assert!(run.summary.ends_with("3 · Ok · Motion { dx: 2, dy: -3 }"));
    }
    let run = simulate(
        include_str!("../programs/packets.cw"),
        &h,
        "route(Packet {tag:0,bytes:0,urgent:true}, [1,2,3,4])",
    )
    .unwrap();
    assert!(run
        .summary
        .contains("Precondition (fallback, state reset) · Decision { queue: 0, accepted: false }"));
}

#[test]
fn metadata_names_arguments_and_profile_are_checked() {
    let h = Profile::parse(HOST).unwrap();
    for bad in [
        "difference(0)",
        "0 0 1 0 10 |",
        "0 0 3 0 10 20 |",
        "0 0 1 0 10 20 1 |",
        "2 2 1 0 10 -1 |",
        "motion(false)",
        "motion(Point { x: 0, y: 32768 })",
    ] {
        let err = simulate(
            SOURCE,
            &h,
            &format!("// skip\n{bad} {}", if bad.ends_with('|') { P } else { "" }),
        )
        .unwrap_err();
        assert!(err.starts_with("simulation line 2"), "{err}");
    }
    assert!(simulate(SOURCE, &h, "// ignored").is_err());
    assert!(simulate(SOURCE, &h, &format!("{P}\n").repeat(4097))
        .unwrap_err()
        .contains("4,096"));
    assert!(
        simulate(include_str!("../programs/library.cw"), &h, "dummy()")
            .unwrap_err()
            .contains("entry")
    );
    let h = Profile { jitter: 200, ..h };
    assert!(simulate(SOURCE, &h, P).unwrap_err().contains("deadline"));
}
