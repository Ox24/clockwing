use clockwing_lang::contract::{counterexample_with, examine_with, Regression, MAX_CASES};
use clockwing_lang::{append_tests, compile, failing_test, format_source, test_program};

#[test]
fn accept_requires_success_and_commits_the_call() {
    // All three forms use the same persistent function instance.
    let src = "fn read(x: u8) -> u8 requires { x != 0 } {
        state last: u8 = 0;
        let old = last;
        last = x;
        return old;
    }";
    let suite = "test keep {
        accept read(99);
        expect read(1) == 99;
        refuse read(0);
        expect read(8) == 0;
    }
    test fresh { expect read(3) == 0; }";
    let formatted = format_source(suite).unwrap();
    assert!(formatted.contains("accept read(99);"));
    assert_eq!(format_source(&formatted).unwrap(), formatted);
    assert!(test_program(src, &formatted).unwrap().contains("5 checks"));
    for (before, after, required) in [
        ("accept read(99)", "accept read(0)", "Precondition"),
        (
            "refuse read(0)",
            "refuse read(1)",
            "expected a refused precondition",
        ),
        ("accept read(99)", "accept read(256)", "argument x"),
        ("accept read(99)", "accept read(1) == 0", "expected ';'"),
        ("accept read(99)", "other read(1)", "'accept'"),
        ("accept read(99)", "expect read(1)", "'=='"),
    ] {
        let why = test_program(src, &suite.replace(before, after)).unwrap_err();
        assert!(why.contains(required), "{why}");
    }
}

#[test]
fn accept_observes_contracts_and_refuse_is_specific() {
    // "accept" is contextual. Existing function names remain legal.
    for (check, body, fault) in [
        ("ensures {result}", "return false;", "Postcondition"),
        ("", "assert false; return true;", "Assertion"),
    ] {
        let src = format!("fn accept()->bool {check} {{ {body} }}");
        for keyword in [
            "expect accept() == true",
            "accept accept()",
            "refuse accept()",
        ] {
            let why = test_program(&src, &format!("test broken {{ {keyword}; }}")).unwrap_err();
            assert!(why.contains(fault) && why.contains("test broken"), "{why}");
        }
    }
    test_program(
        "fn accept() -> bool {return false;}",
        "test ok { accept accept(); }",
    )
    .unwrap();
}

fn find(source: &str, name: &str) -> (String, Option<Regression>) {
    let mut found = None;
    let message = examine_with(source, name, MAX_CASES, |failure| {
        let (why, suite) = failure.reproduce(None);
        found = suite;
        why
    })
    .unwrap_err();
    (message, found)
}

const WINDOW: &str = include_str!("../projects/window/broken.cw");

#[test]
fn shortest_history_reproduces_the_specific_failure_and_runs_after_a_repair() {
    let (why, test) = find(WINDOW, "");
    let test = test.unwrap_or_else(|| panic!("{why}"));
    assert_eq!((test.calls, test.searched), (3, 4));
    assert_eq!(test.last, "push(false)");
    assert!(why.contains("old older = 1, old recent = 1") && why.contains("in 3 calls"));
    assert!(!why.contains("unknown"));
    assert!(test.suite.contains("postcondition of push at line 2"));
    assert_eq!(test.suite.matches("accept push(true);").count(), 2);
    assert!(!test.suite.contains("expect"));
    let why = test_program(WINDOW, &test.suite).unwrap_err();
    assert!(
        why.contains("line 5") && why.contains("Postcondition"),
        "{why}"
    );
    assert_eq!(test.suite, include_str!("../projects/window/sequence.cwt"));
    let repaired = include_str!("../projects/window/fixed.cw");
    assert!(test_program(repaired, &test.suite)
        .unwrap()
        .contains("3 checks"));
    let ok = examine_with(repaired, "", 8, |_| {
        panic!("passing program produced a test")
    })
    .unwrap();
    assert!(ok.contains("8 cases"));
    // A changed precondition cannot masquerade as a fix.
    let excluded = WINDOW.replace("ensures", "requires { bit } ensures");
    assert!(test_program(&excluded, &test.suite)
        .unwrap_err()
        .contains("Precondition"));
}

#[test]
fn unreachability_budget_exhaustion_and_no_legal_inputs_are_distinct() {
    let stuck = "fn read(x:bool)->bool ensures {!result} {state seen:bool=false; return seen;}";
    let (why, suite) = find(stuck, "");
    assert!(
        suite.is_none()
            && why.contains("no successful call history")
            && why.contains("states visited 1, transitions tried 2"),
        "{why}"
    );
    let (why, suite) = find(&stuck.replace("x:bool", "x:u16"), "");
    assert!(
        suite.is_none()
            && why.contains("32768 transitions")
            && why.contains("Reachability is unknown"),
        "{why}"
    );
    let impossible = stuck.replace("ensures", "requires {seen} ensures");
    for (src, limit) in [(impossible.as_str(), 100), (stuck, 1), ("fn invalid", 100)] {
        assert!(examine_with(src, "", limit, |_| panic!("no concrete counterexample")).is_err());
    }
}

#[test]
fn the_search_does_not_follow_rejected_calls_or_failed_updates() {
    let restricted = "fn hold(x:bool)->bool requires {!x} ensures {!result}
        {state held:bool=false; let old=held; held=x; return old;}";
    let (why, suite) = find(restricted, "");
    assert!(
        suite.is_none() && why.contains("no successful call history"),
        "{why}"
    );
    // The SAT witness uses an old cell reachable only if one were to commit
    // an update made by a *failed* call. A different failure exists at seed.
    let src = "fn hold(x:bool)->bool ensures {!result} {
        state held:bool=false; let old=held; held=x; assert !x; return old;
    } entry hold deadline 1ms fallback false;";
    let p = compile(src).unwrap();
    let mut visited = false;
    let why = counterexample_with(
        &p,
        Some(src),
        |_| Ok("sat\nsat\nreplay-model\n((v0 0) (v1 1))".into()),
        |v| {
            visited = true;
            let (why, suite) = v.reproduce(None);
            assert!(suite.is_none());
            why
        },
    )
    .unwrap();
    assert!(
        visited
            && why.contains("no successful call history")
            && why.contains("postcondition of hold"),
        "{why}"
    );
}

#[test]
fn helper_and_size_family_calls_use_source_literals() {
    let src = "enum Token { Empty, Value(bool?) }
        struct Frame { valid: bool, data: [Token;2] }
        fn requireValid(x:bool)->bool requires {x} {return x;}
        fn useFrame[N in 1..=2](f:Frame)->bool {return requireValid(f.valid);}";
    let (why, suite) = find(src, "useFrame[2]");
    let test = suite.unwrap_or_else(|| panic!("{why}"));
    assert_eq!(
        test.last,
        "useFrame[2](Frame { valid: false, data: [Token.Empty, Token.Empty] })"
    );
    assert!(
        test.suite.contains("Called requireValid at line 4")
            && why.contains("precondition of requireValid"),
        "{why}"
    );
    assert!(test_program(src, &test.suite)
        .unwrap_err()
        .contains("Assertion"));
    test_program(
        &src.replace("return requireValid(f.valid);", "return f.valid;"),
        &test.suite,
    )
    .unwrap();
}

#[test]
fn nested_variants_and_repeated_fields_make_concrete_histories() {
    let src = "enum Signal { Idle, Mark(bool?) }
        struct Packet { bits: [bool;2], sig: Signal }
        fn event(p:Packet)->bool ensures {!result} {
            state seen:bool=false;
            let old=seen;
            seen = p.bits[0] && match p.sig {
                Signal.Idle => false, Signal.Mark(b) => match b {some(x)=>x, none=>false}
            };
            return old;
        }";
    let (why, suite) = find(src, "");
    let test = suite.unwrap_or_else(|| panic!("{why}"));
    assert_eq!(test.calls, 2);
    // Eight bit pairs / tag combinations precede the first [true,false].
    // Each bit pair has 4 values (Idle, Mark(None), Mark(False), Mark(True)).
    assert_eq!(test.searched, 12);
    assert!(test.suite.contains("Signal.Mark(some(true))") && test.suite.contains("Signal.Idle"));
    assert!(test_program(src, &test.suite)
        .unwrap_err()
        .contains("Postcondition"));
    test_program(&src.replace("return old;", "return false;"), &test.suite).unwrap();
}

#[test]
fn models_are_complete_numeric_and_replayed_before_export() {
    let src = "fn fail(n:i32)->bool ensures {result} {return n>=0;} entry fail deadline 100us fallback false;";
    let p = compile(src).unwrap();
    for answer in [
        "sat\nsat\nunknown\nreplay-model\n((v0 (- 1)))",
        "sat\nunknown\nreplay-model\n((v0 (- 1)))",
        "sat\nsat\nreplay-model\n((v0 0))",
        "sat\nsat\nreplay-model\n((v0 (- 1)) (v0 (- 1)))",
        "sat\nsat\nreplay-model\n((v0 (- 1)))\nsat",
        "sat\nsat\nreplay-model\n((v0 (- 2147483649)))",
        "sat\nsat\nreplay-model\n((v0 (- +1)))",
        "sat\nsat\nreplay-model\n((v1 (- 1)))",
        "sat\nsat\nreplay-model\n()",
        "timeout",
    ] {
        assert!(
            counterexample_with(&p, Some(src), |_| Ok(answer.into()), |_| panic!("{answer}"))
                .is_err(),
            "{answer}"
        );
    }
    let report = counterexample_with(
        &p,
        Some(src),
        |_| Ok("sat\nsat\nreplay-model\n((v0 (- 2147483648)))".into()),
        |v| {
            let (why, suite) = v.reproduce(None);
            let case = suite.unwrap_or_else(|| panic!("{why}"));
            assert_eq!(case.last, "fail(-2147483648)");
            assert!(test_program(src, &case.suite)
                .unwrap_err()
                .contains("Postcondition"));
            why
        },
    )
    .unwrap();
    assert!(report.contains("input_n -2147483648"));
    let empty =
        "fn fail()->bool ensures {result} {return false;} entry fail deadline 50us fallback false;";
    let p = compile(empty).unwrap();
    assert!(counterexample_with(
        &p,
        Some(empty),
        |_| Ok("sat\nsat\nreplay-model\n((v0 1))".into()),
        |_| panic!()
    )
    .is_err());
    assert!(counterexample_with(
        &p,
        Some(empty),
        |_| Ok("sat\nsat\nreplay-model\n".into()),
        |v| v.reproduce(None).1.unwrap().last
    )
    .unwrap()
    .contains("fail()"));
}

#[test]
fn cli_preserves_existing_files_and_points_to_original_project_lines() {
    use std::{fs, process::Command};
    let dir = std::env::temp_dir().join(format!("clockwing-replay-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let write = |name: &str, s: &str| fs::write(dir.join(name), s).unwrap();
    let cli = |args: &[&str], ok: bool| {
        let result = Command::new(env!("CARGO_BIN_EXE_clockwing"))
            .current_dir(&dir)
            .args(args)
            .output()
            .unwrap();
        assert_eq!(
            result.status.code(),
            Some(if ok { 0 } else { 1 }),
            "{args:?} {result:?}"
        );
        if !ok {
            assert!(result.stdout.is_empty());
        }
        String::from_utf8(result.stderr).unwrap()
    };
    write(
        "first.cw",
        "// joined with CRLF\r\nfn id(x:bool)->bool {return x;}\r\n",
    );
    write(
        "helper.cw",
        "fn valid(x:bool)->bool\n    requires { x }\n{ return x; }",
    );
    let body = "fn send(x:bool)->bool {\n    return valid(x);\n}\n";
    write("send.cw", body);
    write(
        "app.cwp",
        "source first.cw\nsource helper.cw\nsource send.cw",
    );
    let args = ["explore", "app.cwp", "send", "--save-case", "error.cwt"];
    let reason = cli(&args, false);
    assert!(
        reason.contains("helper.cw:2:5: error: counterexample")
            && reason.contains("called valid on send.cw:2")
            && reason.contains("Saved failing test"),
        "{reason}"
    );
    let test = fs::read_to_string(dir.join("error.cwt")).unwrap();
    assert!(
        test.contains("at helper.cw:2")
            && test.contains("at send.cw:2")
            && test.contains("accept send(false)")
    );
    assert!(cli(&["test", "app.cwp", "error.cwt"], false).contains("Assertion"));
    write("error.cwt", "keep this file");
    assert!(cli(&args, false).contains("Could not save"));
    assert_eq!(
        fs::read_to_string(dir.join("error.cwt")).unwrap(),
        "keep this file"
    );
    for args in [
        vec!["explore", "app.cwp", "send", "--save-case", "bad.cw"],
        vec!["explore", "app.cwp", "--save-case"],
        vec!["explore", "app.cwp", "--save-case", "bad.cwt", "unexpected"],
        vec!["verify", "app.cwp", "--save-case", "wrong.cw"],
        vec!["verify", "app.cwp", "--save-case", "bad.cwt", "unexpected"],
    ] {
        cli(&args, false);
    }
    assert!(!dir.join("bad.cwt").exists() && !dir.join("bad.cw").exists());
    write("send.cw", &body.replace("valid(x)", "id(x)"));
    write("error.cwt", &test);
    cli(&["test", "app.cwp", "error.cwt"], true);
    cli(
        &["explore", "app.cwp", "send", "--save-case", "ok.cwt"],
        true,
    );
    assert!(!dir.join("ok.cwt").exists());
    for name in ["app.cwp", "send.cw", "first.cw", "helper.cw", "error.cwt"] {
        fs::remove_file(dir.join(name)).unwrap();
    }
    fs::remove_dir(dir).unwrap();
}

#[test]
fn same_line_repetitions_have_distinct_instruction_numbers() {
    let source = "fn both(bits:[bool;2])->bool {for x in bits {assert x;} return true;}";
    let first = "test fail {accept both([false, false]);}";
    let second = "test fail {accept both([true, false]);}";
    let a = failing_test(source, first).unwrap();
    let b = failing_test(source, second).unwrap();
    assert_eq!(a.line, b.line);
    assert!(a.slot < b.slot);
    let case = find(source, "").1.unwrap();
    let result = failing_test(source, &case.suite).unwrap();
    assert_eq!(
        (result.name, result.calls, result.slot),
        ("both".into(), 1, a.slot)
    );
    let src = "fn f(x:bool)->bool requires {x} {assert false; return true;}
        fn g()->bool {return true;}";
    for (suite, required) in [
        ("test bad {accept f(false);}", "outside the precondition"),
        (
            "test bad {accept f(true);accept f(true);}",
            "call 1 expected Ok",
        ),
        ("test bad {refuse f(false);}", "only 'accept'"),
        ("test bad {accept g();accept f(true);}", "one function"),
        (
            "test bad {accept f(true);} test extra {accept g();}",
            "exactly one",
        ),
        ("test bad {accept g();}", "satisfies its obligations"),
    ] {
        let why = failing_test(src, suite).unwrap_err();
        assert!(why.contains(required), "{why}");
    }
}

#[test]
fn wide_delay_line_is_reached_by_a_typed_call_not_state_injection() {
    let src = "fn previous(x:i32)->i32 ensures {result >= -100} {
        state cached:i32=0; let old=cached; cached=x; return old;
    } entry previous deadline 500us fallback 0;";
    let p = compile(src).unwrap();
    let model = "sat\nsat\nreplay-model\n((v0 7) (v1 (- 2147483648)))";
    for (source, will_reach) in [
        (src.to_string(), true),
        (src.replace("cached=x", "cached=0"), false),
    ] {
        let program = compile(&source).unwrap();
        let log = counterexample_with(
            &program,
            Some(&source),
            |_| Ok(model.into()),
            |v| {
                let (why, case) = v.reproduce(None);
                assert_eq!(case.is_some(), will_reach, "{why}");
                if let Some(test) = case {
                    assert!(test.suite.contains("accept previous(-2147483648);"));
                    assert_eq!(
                        (test.searched, test.calls, test.last),
                        (1, 2, "previous(7)".into())
                    );
                    assert!(test_program(&source, &test.suite)
                        .unwrap_err()
                        .contains("Postcondition"));
                }
                why
            },
        )
        .unwrap();
        if !will_reach {
            assert!(log.contains("Reachability is unknown"), "{log}");
        }
    }
    let different = src.replace("cached=x", "cached=0");
    counterexample_with(
        &p,
        Some(&different),
        |_| Ok(model.into()),
        |v| {
            let (why, case) = v.reproduce(None);
            assert!(why.contains("layouts disagree") && case.is_none());
            why
        },
    )
    .unwrap();
}

#[test]
fn combining_a_test_preserves_text_and_rejects_bad_merges() {
    let new = include_str!("../projects/window/sequence.cwt");
    let existing = "test old {accept push(false);} // keep without a final newline";
    assert_eq!(append_tests(WINDOW, "", new).unwrap(), new);
    let joined = append_tests(WINDOW, existing, new).unwrap();
    assert_eq!(joined, format!("{existing}\n\n{new}"));
    assert!(append_tests(WINDOW, &joined, new)
        .unwrap_err()
        .contains("duplicate test"));
    assert!(append_tests(WINDOW, "test unfinished {", new).is_err());
    assert!(append_tests(WINDOW, &format!("//{}", "x".repeat(65520)), new).is_err());
    assert!(append_tests(WINDOW, existing, "// no commands").is_err());
    test_program(include_str!("../projects/window/fixed.cw"), &joined).unwrap();
}

#[test]
fn independent_step_instances_must_be_reached_together() {
    let src = "fn last(x:bool)->bool {state saved:bool=false; let old=saved; saved=x; return old;}
    fn combined(x:bool)->bool ensures {!result} {
        let left=step last(x);
        let right=step last(!x);
        return left && right;
    }";
    let (why, case) = find(src, "combined");
    assert!(
        why.contains("no successful call history") && case.is_none(),
        "{why}"
    );
    let paired = src.replace("last(!x)", "last(x)");
    let (why, case) = find(&paired, "combined");
    let case = case.unwrap_or_else(|| panic!("{why}"));
    assert_eq!(case.calls, 2);
    assert!(case.suite.contains("accept combined(true);"));
    test_program(src, &case.suite).unwrap();
}
