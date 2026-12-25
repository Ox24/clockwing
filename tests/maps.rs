use clockwing_lang::{
    analyze, check_definitions, compile, contract::examine, evaluate, format_source, test_program,
    trace_calls, wasm, Profile,
};

const TRANSPOSE: &str = include_str!("../programs/transpose.cw");
const EDIT: &str = include_str!("../programs/edit.cw");
const HOST: &str = include_str!("../profiles/local.host");

fn eval(text: &str, call: &str) -> String {
    evaluate(text, &[call.into()]).unwrap()
}

#[test]
fn nested_maps_visit_elements_in_order_and_have_a_tight_deadline() {
    test_program(TRANSPOSE, include_str!("../programs/transpose.cwt")).unwrap();
    let trace = trace_calls(TRANSPOSE, &["transpose[2]([[1, 2], [3, 4]])".into()], true).unwrap();
    let mapped = trace
        .lines()
        .filter_map(|row| row.split_once("\tmap\t").map(|pair| pair.1))
        .collect::<Vec<_>>();
    assert_eq!(
        mapped,
        [
            "[0] = 1",
            "[1] = 3",
            "[0] = [1, 3]",
            "[0] = 2",
            "[1] = 4",
            "[1] = [2, 4]"
        ]
    );
    let host = Profile::parse(HOST).unwrap();
    let p = compile(TRANSPOSE).unwrap();
    let model = analyze(&p, &host);
    assert_eq!(p.code.len(), 64);
    assert_eq!(model.response, 158);
    p.bind(&host).unwrap();
    let late = compile(&TRANSPOSE.replace("158us", "157us")).unwrap();
    assert!(late.bind(&host).is_err());
    assert!(check_definitions(&TRANSPOSE.replace("4 * N * N", "4 * N * N - 1")).is_err());
}

#[test]
fn centering_preserves_the_explicit_loop_guest_at_every_size() {
    let source = include_str!("../programs/center.cw");
    let explicit = source.replace(
        "return map x in xs { x - bias };",
        "var out = [0; N]; for i in 0..N { out[i] = xs[i] - bias; } return out;",
    );
    assert_ne!(source, explicit);
    let host = Profile::parse(HOST).unwrap();
    for n in 1..=4 {
        let version = |program: &str| {
            let code = program
                .replace("entry center[4]", &format!("entry center[{n}]"))
                .replace("fallback [0; 4]", &format!("fallback [0; {n}]"));
            let deployed = compile(&code).unwrap();
            (deployed.code.len(), wasm(&deployed, &host).unwrap())
        };
        assert_eq!(version(source), version(&explicit));
    }
}

#[test]
fn arithmetic_conditionals_and_variable_updates_use_the_result() {
    test_program(EDIT, include_str!("../programs/edit.cwt")).unwrap();
    assert_eq!(eval(EDIT, "edit([1, 2, 3], [2, 3, 1])"), "2");
    let wrong = EDIT.replace("return distance[3];", "return if a == b { 0 } else { 1 };");
    // All source clauses still hold, but the answer is no longer minimal.
    assert_eq!(eval(&wrong, "edit([1, 2, 3], [2, 3, 1])"), "1");
    assert!(test_program(&wrong, include_str!("../programs/edit.cwt")).is_err());
}

#[test]
fn first_class_array_values_preserve_optional_tags_records_and_enum_payloads() {
    let src = "struct Pair { x:i8,y:i8 }
    enum Status { Good(i8), Missing }
    fn reverse(xs:[Pair;2])->[Pair;2] {
        return map p in xs { Pair{x:p.y,y:p.x} };
    }
    fn ratio(xs:[i32;3],d:i32)->[i32?;3] {
        return map x in xs { checked_div(x,d) };
    }
    fn tag(xs:[i8;3])->[Status;3] {
        return map x in xs { if x == 0 {Status.Missing} else {Status.Good(x)} };
    }
    fn flags(xs:[Status;2])->[bool;2] {
        return map x in xs { match x {Status.Good(n)=>n>0, Status.Missing=>false,} };
    }";
    check_definitions(src).unwrap();
    assert_eq!(
        eval(src, "reverse([Pair{x:-3,y:9},Pair{x:4,y:0}])"),
        "[Pair { x: 9, y: -3 }, Pair { x: 0, y: 4 }]"
    );
    assert_eq!(
        eval(src, "ratio([-2147483648,1,0],-1)"),
        "[none, some(-1), some(0)]"
    );
    assert_eq!(
        eval(src, "tag([9,0,-8])"),
        "[Status.Good(9), Status.Missing, Status.Good(-8)]"
    );
    assert_eq!(
        eval(src, "flags([Status.Missing,Status.Good(1)])"),
        "[false, true]"
    );
}

#[test]
fn local_binding_capture_and_ordinary_calls_named_map() {
    let source = "fn map(x:i8)->i32{return x+1;}
        fn use_it(xs:[i8;2],b:i8)->[i32;2]
        ensures {result == map v in xs {v+1+b}}
        {
            let ys=map v in xs {map(v)+b};
            let v=1;
            return map x in ys {x*v};
        }";
    let pretty = format_source(source).unwrap();
    for s in [source, &pretty] {
        assert_eq!(eval(s, "use_it([3,5],-4)"), "[0, 2]");
        assert_eq!(eval(s, "map(1)"), "2");
    }
    assert!(check_definitions(&source.replace("map(v)+b", "map(v)+b+v_not_bound")).is_err());
    assert!(check_definitions(&source.replace("x*v", "x*xs[2]")).is_err());
    assert!(check_definitions(&source.replace("let v=1;", "")).is_err());
    assert!(check_definitions(&source.replace("map x in ys", "map b in ys")).is_err());
}

#[test]
fn bounds_are_signed_and_each_source_is_evaluated_once() {
    let src = "fn get_two(x:i8)->[i8;2]{return [x,0];}
        fn combine(x:i8)->[i32;4] {
            let vals=map i in -2..2 {i};
            let pair=map v in get_two(x) {v+1};
            return map i in 0..4 {vals[i]+pair[0]};
        }
        fn edge()->[i32;2]{return map i in -2147483648..-2147483646 {i};}";
    assert_eq!(eval(src, "edge()"), "[-2147483648, -2147483647]");
    let trace = trace_calls(src, &["combine(4)".into()], true).unwrap();
    assert_eq!(trace.matches("\tcall\tget_two").count(), 1);
    assert_eq!(eval(src, "combine(4)"), "[3, 4, 5, 6]");
}

#[test]
fn path_conditions_govern_each_call() {
    let src = "fn positive(x:u8)->u8 requires {x>0} {return x;}
        fn go(on:bool,xs:[u8;2])->[u8;2] {
            return if on {map x in xs {positive(x)}} else {[0;2]};
        }";
    assert_eq!(eval(src, "go(false,[0,0])"), "[0, 0]");
    assert_eq!(eval(src, "go(true,[1,2])"), "[1, 2]");
    let err = evaluate(src, &["go(true,[1,0])".into()]).unwrap_err();
    // A violated requirement of a nested helper faults the enclosing call.
    assert!(err.contains("Assertion"), "{err}");
    let test = "fn bad(xs:[bool;2])->[bool;2] ensures {result==xs} {return map x in xs {true};}";
    assert!(examine(test, "", 4).unwrap_err().contains("postcondition"));
}

#[test]
fn reject_variable_lengths_even_on_one_path_and_enforce_work_and_storage_limits() {
    let base = "fn f(n:int[0..=4])->[i32;4] {return map i in 0..4 {i};}";
    for range in ["0..n", "n..4", "n..n+4"] {
        let error = check_definitions(&base.replace("0..4", range)).unwrap_err();
        assert!(error.contains("fixed number"), "{error}");
    }
    for range in ["0..0", "1..0", "0..129", "true..4", "n", "[0;3]"] {
        assert!(
            check_definitions(&base.replace("0..4", range)).is_err(),
            "{range}"
        );
    }
    let too_large = "fn f()->i32 {let x=map i in 0..65 {[i;2]};return 0;}";
    assert!(check_definitions(too_large)
        .unwrap_err()
        .contains("128 scalar fields"));
    let too_much = "fn f()->i32 {let x=map i in 0..128 {len(map j in 0..64 {j})};return 0;}";
    assert!(check_definitions(too_much)
        .unwrap_err()
        .contains("8,192 steps"));
    let ok = "fn f()->i32 {let x=map i in 0..128 {i}; return x[127];}";
    assert_eq!(eval(ok, "f()"), "127");
}
