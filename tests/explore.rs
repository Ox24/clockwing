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
        fail.contains("line 17 · loop still active after 1 iteration")
            && fail.contains("encode(16384)"),
        "{fail}"
    );
}
