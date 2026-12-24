use clockwing_lang::{
    compile,
    contract::{counterexample, examine, MAX_CASES},
    evaluate,
};

#[test]
fn limit_is_inclusive_and_preconditions_are_not_assertions() {
    let source =
        "fn positive(x: int[-1..=1]) -> bool requires {x>0} ensures {result} {return true;}";
    let r = examine(source, "", 3).unwrap();
    assert!(r.contains("3 cases · 1 admitted · 2 excluded"));
    assert!(examine(source, "positive", 2)
        .unwrap_err()
        .starts_with("INCONCLUSIVE"));
    assert!(examine(source, "bad", 3).unwrap_err().contains("positive"));
    let impossible = "fn locked() -> bool requires {on} {state on:bool=false;return on;}";
    assert!(examine(impossible, "", 3)
        .unwrap_err()
        .contains("at initialization"));
    assert!(examine("fn zero()->i32 {return 0;}", "", 1)
        .unwrap()
        .contains("1 admitted"));
}

#[test]
fn search_a_specific_library_function_without_inventing_a_release() {
    let library="fn first(x:bool)->bool {return !x;}\nfn second()->bool ensures {result} {return first(true);}";
    assert!(examine(library, "", 10)
        .unwrap_err()
        .contains("first, second"));
    assert!(examine(library, "first", 10).is_ok());
    let failure = examine(library, "second", 10).unwrap_err();
    assert!(
        failure.contains("line 2 · postcondition of second") && failure.contains("with second()"),
        "{failure}"
    );
}

#[test]
fn replay_uses_source_literals_and_checks_the_actual_typed_call() {
    let source = r#"
enum Choice { A, B }
struct Data { tag: Choice, flags: [bool; 2], count: u8? }

fn inner(x: Choice) -> bool requires { x != Choice.A } {return false;}
fn start(p: Data)->bool {return inner(p.tag);}
entry start deadline 200us fallback false;
"#;
    let failure = examine(source, "", 10).unwrap_err();
    assert!(
        failure.contains("line 5 · precondition of inner")
            && failure.contains("called inner on line 6"),
        "{failure}"
    );
    let call = failure.split_once("with ").unwrap().1;
    assert_eq!(
        call,
        "start(Data { tag: Choice.A, flags: [false, false], count: none(int[0..=255]) })"
    );
    assert!(evaluate(source, &[call.into()])
        .unwrap_err()
        .contains("failed"));
    let source = source.replace(
        "return inner(p.tag);",
        "assert match p.count {some(n) => n != 1, none => true}; return true;",
    );
    let failure = examine(&source, "", MAX_CASES).unwrap_err();
    assert!(failure.contains("count: some(1)"), "{failure}");
}

#[test]
fn no_fresh_call_is_advertised_for_an_unreachable_state() {
    let source = "fn hold() -> bool ensures {!result} {state x:bool=false; return x;}";
    let failure = examine(source, "", 2).unwrap_err();
    assert!(
        failure.contains("old x = 1")
            && failure.contains("Reachability is unknown")
            && !failure.contains("with hold"),
        "{failure}"
    );
}

#[test]
fn checked_replay_rejects_bad_solver_models() {
    let source="fn check(x:u8)->bool ensures {result} {return x==0;} entry check deadline 20us fallback false;";
    let p = compile(source).unwrap();
    for invalid in [
        "sat\nsat\nreplay-model\n((v0 0))",
        "sat\nsat\nreplay-model\n((v0 256))",
        "sat\nunsat\nreplay-model\n((v0 1))",
        "sat\nsat\n((v0 1))",
    ] {
        assert!(counterexample(&p, Some(source), |_| Ok(invalid.into())).is_err());
    }
    let fail = counterexample(&p, Some(source), |_| {
        Ok("sat\nsat\nreplay-model\n((v0 1))".into())
    })
    .unwrap();
    assert!(fail.contains("with check(1)"), "{fail}");
}

#[test]
fn find_the_first_integer_that_needs_three_bytes() {
    let source = include_str!("../programs/varint.cw");
    assert!(examine(source, "", 65536)
        .unwrap()
        .contains("65536 admitted"));
    let fail = examine(&source.replace("limit 2", "limit 1"), "", 65536).unwrap_err();
    assert!(
        fail.contains("line 16 · loop still active after 1 iteration")
            && fail.contains("encode(16384)"),
        "{fail}"
    );
}

#[test]
fn bounded_folds_check_the_entire_domain_and_the_last_element() {
    let source = include_str!("../programs/frames.cw").replace("-4095..=4095", "-3..=3");
    assert!(examine(&source, "", 2401)
        .unwrap()
        .contains("2401 admitted"));
    // The particular arithmetic error is still in range and keeps the
    // mean between the endpoints for many arrays. The sum catches it.
    let wrong = source.replace("total += x;", "total += xs[0];");
    assert!(examine(&wrong, "", 2401)
        .unwrap_err()
        .contains("result.mean =="));
    let before = source.replace("hi = max(hi, x);", "hi = max(hi, xs[0]);");
    assert!(examine(&before, "", 2401)
        .unwrap_err()
        .contains("all x in xs"));
    let singleton = "fn value()->i32 {return sum i in -2..2 {sum j in [i,i] {j}};}";
    assert_eq!(evaluate(singleton, &["value()".into()]).unwrap(), "-4");
}

#[test]
fn every_fold_body_is_active_but_outer_control_flow_is_respected() {
    let source = "fn positive(i:u8)->bool requires {i>0} {return true;}
    fn select(xs:[u8;2])->bool {return any x in xs {positive(x)};}";
    assert!(evaluate(source, &["select([1,0])".into()]).is_err());
    let skipped = source.replace("return any", "return true || any");
    assert_eq!(
        evaluate(&skipped, &["select([1,0])".into()]).unwrap(),
        "true"
    );
    let single = source.replace("any x in xs {positive(x)}", "all x in [true] {x}");
    assert_eq!(
        evaluate(&single, &["select([1,0])".into()]).unwrap(),
        "true"
    );
}

#[test]
fn extra_contracts_occupy_real_slots_under_the_same_deadline() {
    use clockwing_lang::{analyze, Profile};
    let host = Profile::parse(include_str!("../profiles/local.host")).unwrap();
    let source = include_str!("../programs/filter.cw");
    let p = compile(source).unwrap();
    let report = analyze(&p, &host);
    report.require().unwrap();
    assert_eq!((p.code.len(), report.response), (42, 114));
    let other = source.replace("0..2 {", "0..N {").replace(
        "(after(history)[i] + after(history)[3 - i])",
        "after(history)[i]",
    );
    let longer = compile(&other).unwrap();
    let bound = analyze(&longer, &host);
    assert_eq!((longer.code.len(), bound.response), (44, 118));
    bound.require().unwrap();
    let busy = Profile { jitter: 18, ..host };
    analyze(&p, &busy).require().unwrap();
    let busy_bound = analyze(&longer, &busy);
    assert_eq!(busy_bound.response, 126);
    assert!(busy_bound.require().is_err());
}
