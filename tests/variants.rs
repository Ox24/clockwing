use clockwing_lang::{
    analyze, check_definitions, compare_return, compile,
    contract::{
        explore,
        Scope::{Outputs, PackedOutputs, PackedTransition, Transition},
    },
    core::{Fault, Machine, Stamp},
    evaluate, format_source, inspect, test_program, trace_calls, Profile,
};

const CREDIT: &str = include_str!("../programs/credit.cw");
const HOST: &str = include_str!("../profiles/local.host");

fn values(words: &[i32]) -> [u8; 128] {
    let mut result = [0; 128];
    for (v, dst) in words.iter().zip(result.chunks_exact_mut(4)) {
        dst.copy_from_slice(&v.to_le_bytes());
    }
    result
}

fn eval(src: &str, call: &str) -> String {
    evaluate(src, &[call.into()]).unwrap()
}

#[test]
fn all_packed_three_request_histories_and_deadline_recovery() {
    // All 27 encodings of the seven possible requests. In particular
    // neither inactive quantity is fixed by this generator.
    test_program(CREDIT, include_str!("../programs/credit.cwt")).unwrap();
    let host = Profile::parse(HOST).unwrap();
    let p = compile(CREDIT).unwrap();
    assert_eq!(analyze(&p, &host).response, 210);
    for d in [209, 210] {
        let q = compile(&CREDIT.replace("500us", &format!("{d}us"))).unwrap();
        assert_eq!(q.bind(&host).is_ok(), d == 210);
    }
    let task = p.bind(&host).unwrap();
    let mut checked = 0;
    for seed in 0..27i32.pow(3) {
        let mut machine = Machine::new(&task);
        let mut state = 1;
        let mut n = seed;
        for _ in 0..3 {
            let frame = n % 27;
            n /= 27;
            let (op, take, give) = (frame / 9, 1 + frame / 3 % 3, 1 + frame % 3);
            let input = values(&[op, take, give]);
            let delta = [-take, give, 0][op as usize];
            let after = state + delta;
            let expected = match after {
                ..0 => [1, 0, -after],
                4.. => [2, 0, 1],
                _ => {
                    state = after;
                    [0, after, 1]
                }
            };
            let r = machine.prepare(&task, &input, Stamp::default()).finish(0);
            assert_eq!(r.fault, Fault::Ok);
            assert_eq!(r.output, &values(&expected));
            checked += 1;
        }
        let read = values(&[2, 3, 2]);
        let at = machine.prepare(&task, &read, Stamp::default()).finish(490);
        assert_eq!((at.fault, at.output), (Fault::Ok, &values(&[0, state, 1])));
        let late = machine.prepare(&task, &read, Stamp::default()).finish(491);
        assert_eq!(
            (late.fault, late.output),
            (Fault::Late, &values(&[3, 0, 1]))
        );
        let reset = machine.prepare(&task, &read, Stamp::default()).finish(0);
        assert_eq!(
            (reset.fault, reset.output),
            (Fault::Ok, &values(&[0, 1, 1]))
        );
    }
    assert_eq!(checked, 59_049);

    // Every wire slot must have a legal representation, even on Read.
    for bad in [
        [3, 1, 1],
        [-1, 1, 1],
        [2, 0, 1],
        [2, 2, 4],
        [0, 2, 0],
        [1, 0, 3],
    ] {
        let mut m = Machine::new(&task);
        let r = m.prepare(&task, &values(&bad), Stamp::default()).finish(0);
        assert_eq!(r.fault as u8, 3);
        assert_eq!(r.output, &values(&[3, 0, 1]));
    }
}

#[test]
fn ignored_fields_are_not_alternative_return_values() {
    let p = compile(CREDIT).unwrap();
    for scope in [Outputs, Transition] {
        let r = explore(&p, scope, 20_736).unwrap();
        assert!(
            r.contains("108 admitted contexts · 504 permitted assignments · 20736 evaluations"),
            "{r}"
        );
    }
    for scope in [PackedOutputs, PackedTransition] {
        let r = explore(&p, scope, 20_736).unwrap();
        assert!(r.contains("Different · result.Need"), "{r}");
    }
    assert!(
        compare_return(CREDIT, "transfer(Request.Take(3))", "Reply.Need(2)")
            .unwrap()
            .starts_with("Matches")
    );
    for alt in [
        "Reply.Full",
        "Reply.Need(1)",
        "Reply.Balance(0)",
        "Reply.Unavailable",
    ] {
        assert!(compare_return(CREDIT, "transfer(Request.Take(3))", alt)
            .unwrap()
            .starts_with("Excluded"));
    }
    for invalid in [
        "Reply.Need(0)",
        "Reply.Full(2)",
        "Reply.Balance(false)",
        "Reply.Need",
        "Request.Read",
        "Reply.Need(3,4)",
    ] {
        assert!(compare_return(CREDIT, "transfer(Request.Take(3))", invalid).is_err());
    }
    let weak = CREDIT.replace(
        "target == -missing && current == old",
        "target < 0 && current == old",
    );
    test_program(&weak, include_str!("../programs/credit.cwt")).unwrap();
    let allowed = compare_return(&weak, "transfer(Request.Take(3))", "Reply.Need(1)").unwrap();
    assert!(allowed.contains("Alternative permitted"));
    assert!(explore(&compile(&weak).unwrap(), Transition, 20_736)
        .unwrap()
        .contains("Different · result.Need"));
}

#[test]
fn every_pair_of_nested_wire_values_matches_the_expected_structural_relation() {
    // The top-level option surrounds a three-way choice, one of whose
    // values is itself optional. Boolean slots have width one.
    let src = "enum Msg{A(bool?),B([bool;2]),C}
        fn equal(a:Msg?,b:Msg?)->bool{return a==b;}
        entry equal deadline 1ms fallback false;";
    let host = Profile::parse(HOST).unwrap();
    let p = compile(src).unwrap();
    let task = p.bind(&host).unwrap();
    let mut m = Machine::new(&task);
    let decode = |i: i32| {
        let tag = i / 32;
        let w = [i & 1, tag, i >> 1 & 1, i >> 2 & 1, i >> 3 & 1, i >> 4 & 1];
        let value = if w[0] == 0 {
            0
        } else {
            match tag {
                0 if w[2] == 0 => 1,
                0 => 2 + w[3],
                1 => 4 + 2 * w[4] + w[5],
                _ => 8,
            }
        };
        (w, value)
    };
    for a in 0..96 {
        for b in 0..96 {
            let (x, u) = decode(a);
            let (y, v) = decode(b);
            let input = p.image(&[x, y].concat()).unwrap();
            let r = m.prepare(&task, &input, Stamp::default()).finish(0);
            assert_eq!(r.fault, Fault::Ok);
            assert_eq!(r.output[0], u8::from(u == v), "{x:?} {y:?}");
        }
    }
    assert_eq!(
        eval(src, "equal(some(Msg.A(none(bool))),none(Msg))"),
        "false"
    );
    assert_eq!(eval(src, "equal(some(Msg.C),some(Msg.C))"), "true");
    assert_eq!(
        eval(
            src,
            "equal(some(Msg.B([true,false])),some(Msg.B([true;2])))"
        ),
        "false"
    );
}

#[test]
fn selection_binds_a_copy_for_one_branch_and_the_original_tag_only_once() {
    let src = "enum Token { Byte(u8), Stop, Count(u8) }
        type Item=Token;
        fn inspect_item(x:Item)->u8{
            var subject=x;
            var out:u8=0;
            match subject {
                Token.Count(n)=>{subject=Token.Byte(9);out=n;},
                Item.Stop=>{return 11;},
                Item.Byte(n)=>{subject=Token.Count(3);out=n;},
            }
            let n=1;
            return if subject==x {n} else {out};
        }";
    let pretty = format_source(src).unwrap();
    assert_eq!(format_source(&pretty).unwrap(), pretty);
    for arg in [
        "Token.Byte(0)",
        "Token.Count(0)",
        "Item.Byte(255)",
        "Item.Count(255)",
        "Token.Stop",
    ] {
        let call = format!("inspect_item({arg})");
        let value = if arg.contains("Stop") {
            "11"
        } else if arg.contains("255") {
            "255"
        } else {
            "0"
        };
        assert_eq!(eval(&pretty, &call), value);
        let trace = trace_calls(src, &[call], true).unwrap();
        assert_eq!(trace.matches("\tmatch\t").count(), 1);
    }
    let lines = inspect(src, true).unwrap();
    assert!(lines.contains("inspect_item(Token.Byte(0))"));
    for (a, b) in [
        ("out=n;", "n=4;"),
        ("Count(n)", "Count"),
        ("Byte(n)", "Byte(x)"),
        ("let n=1;", ""),
        ("Item.Stop", "Item.Stop(k)"),
    ] {
        assert!(check_definitions(&src.replace(a, b)).is_err(), "{a} {b}");
    }
}

#[test]
fn constructors_respect_guarded_calls_state_and_loop_transfers() {
    let guarded = "enum E{Ok(bool),Other}
        fn active(x:bool)->bool requires{x} {return x;}
        fn use_it(x:bool)->bool{return !x || E.Ok(active(x))==E.Ok(true);}";
    for call in ["use_it(false)", "use_it(true)"] {
        assert_eq!(eval(guarded, call), "true");
    }
    let src = "enum E{One(u8),Skip,Fail(bool)}
        fn prev(e:E)->E ensures{result==old && after(old)==e}{
            state old:E=E.One(7);
            let v=old;old=e;return v;}
        fn first(seq:[E;3])->u8? {
            for event in seq {
                match event {
                    E.One(n)=>{return some(n);},
                    E.Skip=>{continue;},
                    E.Fail(stop)=>{if stop {break;}}
                }
            }
            return none(u8);
        }";
    let calls = [
        "prev(E.Skip)",
        "prev(E.Fail(true))",
        "prev(E.One(0))",
        "first([E.Fail(false),E.Skip,E.One(8)])",
        "first([E.Fail(true),E.One(9),E.Skip])",
    ];
    assert_eq!(
        evaluate(src, &calls.map(str::to_string)).unwrap(),
        "E.One(7)\nE.Skip\nE.Fail(true)\nsome(8)\nnone"
    );
}
