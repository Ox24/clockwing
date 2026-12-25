use clockwing_lang::{
    analyze, check_definitions, compile, evaluate, format_source, test_program, trace_calls, wasm,
    Profile,
};

const MIN: &str = include_str!("../projects/fold/cheapest.cw");
const DIGITS: &str = include_str!("../projects/fold/decimal.cw");
const LONG: &str = include_str!("../projects/fold/advance.cw");
const HOST: &str = include_str!("../profiles/local.host");

fn eval(text: &str, call: &str) -> String {
    evaluate(text, &[call.into()]).unwrap()
}

#[test]
fn examples_and_one_microsecond_boundary() {
    let host = Profile::parse(HOST).unwrap();
    for (source, suite) in [
        (MIN, include_str!("../projects/fold/cheapest.cwt")),
        (DIGITS, include_str!("../projects/fold/decimal.cwt")),
        (LONG, include_str!("../projects/fold/advance.cwt")),
    ] {
        test_program(source, suite).unwrap();
        let p = compile(source).unwrap();
        let delay = analyze(&p, &host).response;
        assert_eq!(delay, i64::from(p.deadline));
        p.bind(&host).unwrap();
        let short = source.replace(&format!("{delay}us"), &format!("{}us", delay - 1));
        assert!(compile(&short).unwrap().bind(&host).is_err());
        let pretty = format_source(source).unwrap();
        assert_eq!(pretty, format_source(&pretty).unwrap());
        assert_eq!(
            wasm(&p, &host).unwrap(),
            wasm(&compile(&pretty).unwrap(), &host).unwrap()
        );
    }
}

#[test]
fn visit_order_and_array_elements() {
    let loop_code = DIGITS.replace(
        "return fold d in digits with value: int[0..=9999] = 0 { 10 * value + d };",
        "var value: int[0..=9999] = 0; for d in digits {value = 10*value+d;} return value;",
    );
    assert_ne!(loop_code, DIGITS);
    let host = Profile::parse(HOST).unwrap();
    let binary = |s: &str| wasm(&compile(s).unwrap(), &host).unwrap();
    assert_eq!(binary(&loop_code), binary(DIGITS));
    let trace = trace_calls(DIGITS, &["decimal([1,0,9,3])".into()], true).unwrap();
    let values = trace
        .lines()
        .filter_map(|row| row.split_once("\tfold\t").map(|pair| pair.1))
        .collect::<Vec<_>>();
    assert_eq!(
        values,
        [
            "value = 0 (seed)",
            "value = 1",
            "value = 10",
            "value = 109",
            "value = 1093"
        ]
    );
    assert_eq!(eval(LONG, "advance(255)"), "383");
    assert_eq!(
        eval(MIN, "cheapest([-1,-1,0,-2],3)"),
        eval(MIN, "cheapest([-1,1,1,1],1)")
    );
    let wrong = MIN.replace("costs[i] < p.cost", "costs[i] <= p.cost");
    let fault = evaluate(&wrong, &["cheapest([-1,-1,0,-2],3)".into()]).unwrap_err();
    assert!(fault.contains("Postcondition"), "{fault}");
}

#[test]
fn seed_is_once_even_when_all_positions_skipped() {
    let src = "fn begin()->i8{return -2;} fn end(n:int[-3..=1])->i8{return n;}
        fn seed(x:u8)->u8 requires {x>0} {return x;}
        fn go(n:int[-3..=1],x:u8)->i32 {
            return fold i in begin()..end(n) with z:i32=seed(x) {z*2+i};
        }";
    for (n, result, count) in [(-3, 4, 0), (-2, 4, 0), (-1, 6, 1), (0, 11, 2), (1, 22, 3)] {
        let call = format!("go({n},4)");
        assert_eq!(eval(src, &call), result.to_string());
        let trace = trace_calls(src, &[call], true).unwrap();
        let mut calls = trace
            .lines()
            .filter_map(|r| r.split_once("\tcall\t").map(|(_, s)| s));
        for name in ["go", "begin", "end", "seed"] {
            assert!(calls.next().unwrap().starts_with(name), "{trace}");
        }
        assert!(calls.next().is_none());
        assert_eq!(trace.matches("\tfold\t").count(), count + 1);
    }
    assert!(evaluate(src, &["go(-3,0)".into()])
        .unwrap_err()
        .contains("Assertion"));
}

#[test]
fn preconditions_are_guarded_by_both_outer_branch_and_position() {
    let src = "fn ok(x:i8)->bool requires {x>0} {return true;}
        fn go(run:bool,n:int[0..=2],xs:[i8;2])->bool{
            return run && fold i in 0..n with passed:bool=true {passed && ok(xs[i])};
        }";
    for (call, expected) in [
        ("go(false,2,[0,0])", "false"),
        ("go(true,0,[0,0])", "true"),
        ("go(true,1,[3,0])", "true"),
    ] {
        assert_eq!(eval(src, call), expected);
    }
    assert!(evaluate(src, &["go(true,2,[3,0])".into()])
        .unwrap_err()
        .contains("Assertion"));
    let bad_seed = src
        .replace("passed:bool=true", "passed:bool=ok(xs[0])")
        .replace("passed && ok(xs[i])", "passed");
    assert_eq!(eval(&bad_seed, "go(false,0,[0,0])"), "false");
    assert!(evaluate(&bad_seed, &["go(true,0,[0,0])".into()]).is_err());
}

#[test]
fn reject_bad_seed_intermediate_narrowing_and_unsafe_arithmetic() {
    let base = "fn f()->i32 {return fold i in 0..2 with x:u8=0 {if i==0 {256} else {0}};}";
    let error = check_definitions(base).unwrap_err();
    assert!(error.contains("fold update"), "{error}");
    assert!(check_definitions(&base.replace("256", "255")).is_ok());
    assert!(check_definitions(&base.replace("u8=0", "u8=-1"))
        .unwrap_err()
        .contains("fold seed"));
    for body in [
        "x+2147483647",
        "[x;2]",
        "true",
        "none(u8)",
        "i+256",
        "z",
        "x-1",
        "x/0",
    ] {
        let text = format!("fn f()->i32 {{return fold i in 0..2 with x:u8=1 {{{body}}};}}");
        assert!(check_definitions(&text).is_err(), "{body}");
    }
    let dead = "fn f(n:int[0..=2])->u8 {return fold i in n..n with x:u8=0 {x+256};}";
    assert!(check_definitions(dead).is_err());
    let work =
        "fn f()->i32 {return fold i in 0..128 with x:i32=0 {fold j in 0..64 with y:i32=x {y}};}";
    assert!(check_definitions(work).unwrap_err().contains("8,192 steps"));
}

#[test]
fn lexical_scope_nominal_types_and_contextual_identifiers() {
    let src = "fn fold(with:i8)->i8{return with;}
    fn f(x:i8)->i32{return fold v in [fold(x),2] with z:i32=3 {z*v};}";
    assert_eq!(eval(src, "f(-4)"), "-24");
    for (a, b) in [
        ("v in", "x in"),
        ("z:i32", "v:i32"),
        ("z:i32", "x:i32"),
        ("z:i32", "z"),
        ("=3", "=z"),
        ("=3", "=v"),
        ("with z", "z"),
        ("z*v};", "z*v}+v;"),
        ("z*v};", "z*v}+z;"),
        ("[fold(x),2]", "0..0"),
        ("[fold(x),2]", "0..129"),
    ] {
        let wrong = src.replace(a, b);
        assert!(check_definitions(&wrong).is_err(), "{wrong}");
    }
    let kinds = "enum A{X,Y} enum B{X,Y} fn f()->A{return fold i in 0..2 with z:A=A.X {B.Y};}";
    assert!(check_definitions(kinds).is_err());
    let nested="fn f(xs:[[i8;2];2])->[i32;2] {return map row in xs {fold item in row with z:i32=0 {z-item}};}";
    assert_eq!(eval(nested, "f([[1,2],[-1,4]])"), "[-3, -3]");
    let vector = "fn f()->[i32;2]{return fold x in [1,2,3] with z:[i32;2]=[0;2] {[z[1],x]};}";
    assert_eq!(eval(vector, "f()"), "[2, 3]");
}
