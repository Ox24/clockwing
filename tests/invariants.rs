use clockwing_lang::contract::{examine_with, Regression, MAX_CASES};
use clockwing_lang::{
    analyze, check_definitions, compile, evaluate, failing_test, format_source, simulate,
    test_program, trace_calls, Profile,
};

const ROLL: &str = include_str!("../projects/rolling/rolling.cw");
const RAILS: &str = include_str!("../projects/rolling/rails.cw");
const HOST: &str = include_str!("../profiles/local.host");

fn fails(src: &str, phrase: &str) {
    let report = check_definitions(src).unwrap_err();
    assert!(report.contains(phrase), "{report}");
}

fn witness(src: &str, name: &str) -> (String, Option<Regression>) {
    let mut found = None;
    let report = examine_with(src, name, MAX_CASES, |failure| {
        let (why, suite) = failure.reproduce(None);
        found = suite;
        why
    })
    .unwrap_err();
    (report, found)
}

#[test]
fn the_predicate_must_hold_before_any_assumptions() {
    let bad = RAILS.replace("= true;", "= false;");
    fails(&bad, "initial state violates state invariant");
    fails(
        &bad.replace("ensures", "requires { false } ensures"),
        "initial state",
    );
    fails(
        &RAILS.replace("positive != negative }", "false }"),
        "initial state",
    );
    let late = ROLL.replace("invariant {", "invariant { N < 4 }\n    invariant {");
    fails(&late, "rolling[4]");
    fails(&late, "initial state violates");
    fails(
        "fn unused() -> bool { state x: bool = false; invariant { x } return true; }
        fn used() -> bool {return true;}
        entry used deadline 2ms fallback false;",
        "initial state",
    );
}

#[test]
fn a_predicate_has_its_own_scope() {
    fails(
        "fn id(x:bool)->bool {invariant {x} return x;}",
        "needs local state",
    );
    for term in [
        "bit",
        "result",
        "after(positive)",
        "valid",
        "1",
        "unknown",
        "result(dx)",
    ] {
        let src = RAILS.replace(
            "invariant { positive != negative }",
            &format!("invariant {{ {term} }}"),
        );
        assert!(check_definitions(&src).is_err(), "{src}");
    }
    let body = RAILS.replace(
        "invariant { positive != negative }",
        "invariant { id(negative) }",
    );
    fails(
        &format!("fn id(x:bool)->bool {{ return x; }}\n{body}"),
        "cannot call user functions",
    );
    fails(
        &RAILS.replace(
            "invariant { positive != negative }",
            "invariant { 1 / 0 == 0 }",
        ),
        "zero",
    );
    assert!(check_definitions(&RAILS.replace("invariant {", "let v = 1; invariant {")).is_err());
    let src = format!(
        "const ZERO = 0;\n{}",
        ROLL.replace(
            "invariant {",
            "invariant { len(samples) == N && total >= ZERO }\n    invariant {"
        )
    );
    assert_eq!(
        check_definitions(&src)
            .unwrap()
            .matches("state invariants 2")
            .count(),
        3
    );
}

#[test]
fn invariant_is_contextual_and_formatting_preserves_clauses() {
    let simple = "fn invariant(invariant:i8)->i8{return invariant;}";
    assert_eq!(evaluate(simple, &["invariant(17)".into()]).unwrap(), "17");
    let src = "fn testIt(x:bool)->bool{state invariant:bool=false;invariant { invariant == false }invariant{!invariant}invariant=false;return x;}";
    let formatted = format_source(src).unwrap();
    assert!(formatted.contains("    invariant { invariant == false }\n    invariant { !invariant }\n\n    invariant = false;"),"{formatted}");
    assert_eq!(format_source(&formatted).unwrap(), formatted);
    assert_eq!(
        evaluate(&formatted, &["testIt(true)".into()]).unwrap(),
        "true"
    );
    for file in [ROLL, RAILS] {
        assert_eq!(format_source(file).unwrap(), file);
    }
}

#[test]
fn the_cost_includes_both_sides_of_the_boundary() {
    let h = Profile::parse(HOST).unwrap();
    let bare = ROLL.replace(
        "    invariant { total == sum i in 0..N { samples[i] } }\n",
        "",
    );
    for (n, ops) in [(2, 34), (3, 41), (4, 48)] {
        let entry = |src: &str| {
            compile(&src.replace("entry rolling[4]", &format!("entry rolling[{n}]"))).unwrap()
        };
        let checked = entry(ROLL);
        let unchecked = entry(&bare);
        assert_eq!(checked.code.len(), ops);
        assert_eq!(checked.states.len(), n + 1);
        assert_eq!(checked.states, unchecked.states);
        assert_eq!(checked.code.len() - unchecked.code.len(), 2 * (n + 1));
        assert_eq!(analyze(&checked, &h).response, 30 + (2 * ops) as i64);
    }
    let short = ROLL.replace("126us", "125us");
    assert!(simulate(&short, &h, "rolling[4](25)")
        .unwrap_err()
        .contains("deadline"));

    let over = RAILS.replace("-> bool", "-> bool budget 12 ops");
    fails(&over, "budget");
    check_definitions(&over.replace("12 ops", "13 ops")).unwrap();
}

#[test]
fn state_is_restored_on_a_fault_even_when_zero_is_a_normal_result() {
    let h = Profile::parse(HOST).unwrap();
    let sim = simulate(ROLL, &h, include_str!("../projects/rolling/rolling.cwr")).unwrap();
    assert_eq!(
        sim.summary.lines().collect::<Vec<_>>(),
        [
            "1 · Ok · 17",
            "2 · Ok · 272",
            "3 · Ok · 282",
            "4 · Late (fallback, state reset) · 0",
            "5 · Ok · 23",
            "6 · Sequence (fallback, state reset) · 0",
            "7 · Ok · 0",
            "8 · Ok · 16",
        ]
    );
    test_program(ROLL, include_str!("../projects/rolling/rolling.cwt")).unwrap();
}

#[test]
fn a_missing_assignment_has_a_replayable_counterexample() {
    let broken = RAILS.replace("negative = !bit;", "negative = bit;");
    check_definitions(&broken).unwrap();
    let (why, test) = witness(&broken, "rails");
    assert!(
        why.contains("state invariant before commit in rails"),
        "{why}"
    );
    let test = test.unwrap();
    assert_eq!(test.calls, 1);
    let fail = failing_test(&broken, &test.suite).unwrap();
    assert_eq!(fail.slot, 9);
    test_program(RAILS, &test.suite).unwrap();
    assert!(examine_with(RAILS, "rails", MAX_CASES, |_| panic!()).is_ok());
    let (why, case) = witness(include_str!("../projects/window/rails.cw"), "rails");
    assert!(
        case.is_none() && why.contains("no successful call history"),
        "{why}"
    );
}

#[test]
fn preservation_is_stronger_than_search_from_initialization() {
    let text = "fn advance() -> int[0..=2] {
        state x: int[0..=2] = 0;
        invariant { x < 2 }
        if x == 1 { x = 2; }
        return x;
    }";
    let (why, case) = witness(text, "advance");
    assert!(
        why.contains("no successful call history") && case.is_none(),
        "{why}"
    );
    let better = text.replace("x < 2", "x == 0");
    assert!(examine_with(&better, "advance", MAX_CASES, |_| panic!()).is_ok());
    assert_eq!(
        evaluate(&better, &["advance()".into(), "advance()".into()]).unwrap(),
        "0\n0"
    );
}

#[test]
fn each_nested_owner_has_a_separate_pair_and_all_updates_commit_together() {
    let owner = "fn toggle(x:bool) -> bool history 1 {
        state yes:bool=false;
        state no:bool=true;
        invariant { yes != no }
        let was = yes;
        yes = x;
        no = !x;
        return was;
    }
    fn pair(a:bool,b:bool) -> [bool;2] history 1 {
        state ready:bool=true;
        invariant { ready }
        let left = step toggle(a);
        let right = step toggle(b);
        return [left,right];
    }
    entry pair deadline 500us fallback [false,false];";
    let calls = [
        "pair(true,false)".into(),
        "pair(false,true)".into(),
        "pair(false,false)".into(),
    ];
    assert!(check_definitions(owner)
        .unwrap()
        .contains("state invariants 3"));
    let trace = trace_calls(owner, &calls, true).unwrap();
    assert_eq!(trace.matches("\tinvariant\ttrue").count(), 9);
    assert_eq!(trace.matches("\tpreserve\ttrue").count(), 9);
    assert!(trace.contains("left.yes = true"));
    let broken = owner.replace("no = !x;", "no = true;");
    let trace = trace_calls(&broken, &calls, true).unwrap();
    assert!(trace.contains("preserve\tfalse"));
    assert!(trace.contains("reset\tpair · Postcondition"));
    let (why, case) = witness(&broken, "pair");
    assert!(
        case.is_some() && why.contains("state invariant before commit in toggle"),
        "{why}"
    );
    test_program(owner, &case.unwrap().suite).unwrap();
}

#[test]
fn optional_and_enumerated_cells_are_checked_as_typed_data() {
    let src = "enum Mode { Idle, Ready }
        fn store(sample:u8?) -> u8? {
            state item:u8? = none(u8);
            state mode: Mode = Mode.Idle;
            invariant { (mode == Mode.Idle) == (item == none(u8)) }
            item = sample;
            mode = if sample == none(u8) { Mode.Idle } else { Mode.Ready };
            return item;
        }";
    let report = check_definitions(src).unwrap();
    assert!(report.contains("state invariants 1"));
    assert_eq!(
        evaluate(src, &["store(some(0))".into(), "store(none(u8))".into()]).unwrap(),
        "some(0)\nnone"
    );
    fails(
        &src.replace("mode: Mode = Mode.Idle", "mode: Mode = Mode.Ready"),
        "initial state",
    );
}
