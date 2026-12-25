use clockwing_lang::{
    analyze, check_definitions, compile, evaluate, format_source, simulate, test_program,
    trace_calls, Profile,
};

const RX: &str = include_str!("../projects/recovery/receive.cw");
const PAIR: &str = include_str!("../projects/recovery/parallel.cw");
const HOST: &str = include_str!("../profiles/local.host");

fn run(src: &str, calls: &[&str]) -> String {
    evaluate(
        src,
        &calls.iter().map(|x| x.to_string()).collect::<Vec<_>>(),
    )
    .unwrap()
}

#[test]
fn parent_restart_reaches_both_cells_but_never_the_other_instance() {
    test_program(PAIR, include_str!("../projects/recovery/parallel.cwt")).unwrap();
    let p = compile(PAIR).unwrap();
    assert_eq!(
        p.states,
        ["l.saved", "l.child.prev", "r.saved", "r.child.prev"]
    );
    assert_eq!(p.code.len(), 29);
    let inputs = [
        "parallel(9,10,false,false)",
        "parallel(11,12,false,true)",
        "parallel(13,14,true,false)",
    ]
    .map(String::from);
    let trace = trace_calls(PAIR, &inputs, true).unwrap();
    assert_eq!(trace.matches("\trestart\t").count(), 3);
    assert_eq!(trace.matches("\trestart\tl.child.prev = 7").count(), 2);
    assert!(trace.contains("\trestart\tl.saved = 3"));
    assert!(!trace.contains("\trestart\tr."));
    assert_eq!(format_source(PAIR).unwrap(), PAIR);
}

#[test]
fn the_current_value_is_consumed_even_on_consecutive_restarts() {
    let source = "
        fn sum2(x:u8) -> u16
            ensures { result == x + old }
            ensures { after(old) == x }
        { state old:u8=11; let y=x+old; old=x;return y; }
        fn run(x:u8,cut:bool) -> u16 {
            let n:u16=step sum2(x) restart if cut;
            return n;
        }";
    assert_eq!(
        run(
            source,
            &[
                "run(2,false)",
                "run(5,true)",
                "run(10,true)",
                "run(6,false)"
            ]
        ),
        "13\n16\n21\n16"
    );
}

#[test]
fn startup_wrap_missing_duplicates_half_range_and_resumption() {
    assert_eq!(format_source(RX).unwrap(), RX);
    test_program(RX, include_str!("../projects/recovery/receive.cwt")).unwrap();
    let host = Profile::parse(HOST).unwrap();
    let p = compile(RX).unwrap();
    assert_eq!((p.code.len(), p.states.len()), (140, 5));
    assert_eq!(analyze(&p, &host).response, 310);
    let sim = simulate(RX, &host, include_str!("../projects/recovery/receive.cwr")).unwrap();
    let rows: Vec<_> = sim.summary.lines().collect();
    for (n, result) in [
        (2, "Gap, change: none"),
        (3, "Next, change: some(1)"),
        (6, "Late (fallback, state reset)"),
        (7, "First, change: none"),
        (8, "Next, change: some(16)"),
        (9, "Sequence (fallback, state reset)"),
        (10, "First, change: none"),
        (11, "Next, change: some(-8)"),
    ] {
        assert!(rows[n].contains(result), "{}", rows[n]);
    }
    for i in [6, 9] {
        assert!(rows[i].ends_with("Status.Fault, change: none }"));
    }
    let call = "receive(true,false,0,9)";
    assert!(simulate(&RX.replace("350us", "310us"), &host, call).is_ok());
    assert!(simulate(&RX.replace("350us", "309us"), &host, call)
        .unwrap_err()
        .contains("deadline"));
}

#[test]
fn restart_is_contextual_and_requires_a_boolean_on_an_unconditional_step() {
    assert_eq!(
        run(
            "fn restart(restart:bool)->bool{return !restart;}",
            &["restart(false)"]
        ),
        "true"
    );
    for tail in [
        "restart left",
        "restart if 0",
        "restart if [true]",
        "restart if l[0] == 1",
        "restart if left restart if inner",
        "restart if",
    ] {
        let src = PAIR.replace("restart if left", tail);
        assert!(check_definitions(&src).is_err(), "{tail}");
    }
    for body in [
        "let v = f(a) restart if a;",
        "var v = step f(a) restart if a;",
        "if a { let v = step f(a) restart if a; }",
        "if a { return a; } let v = step f(a) restart if a;",
    ] {
        let src = format!(
            "fn f(x:bool)->bool {{ state b:bool=false;b=x;return b; }}
            fn run(a:bool)->bool {{ {body} return false; }}"
        );
        assert!(check_definitions(&src).is_err(), "{body}");
    }
    let pure =
        "fn f()->bool{return true;} fn run()->bool{let v=step f() restart if true;return v;}";
    assert!(check_definitions(pure).is_err());
}

#[test]
fn checks_are_strict_and_arguments_are_evaluated_before_the_clause() {
    let src = "fn flip(x:bool)->bool {state v:bool=false; let old=v;v=x;return old;}
        fn arg(x:bool)->bool {assert x;return x;}
        fn guard(x:bool)->bool {assert x;return false;}
        fn child(a:bool,b:bool)->bool {
            let y=step flip(arg(a)) restart if guard(b);
            return y;
        }
        fn parent(a:bool,b:bool)->bool {
            let r=step child(a,b) restart if true;
            return r;
        }";
    let x = trace_calls(src, &["parent(false,false)".into()], true).unwrap();
    assert!(
        x.contains("\tcall\targ") && !x.contains("\tcall\tguard"),
        "{x}"
    );
    let x = trace_calls(src, &["parent(true,false)".into()], true).unwrap();
    assert_eq!(x.matches("\tcall\tguard").count(), 1);
    assert!(!x.contains("\tcall\tflip"));
    let x = trace_calls(src, &["parent(true,true)".into()], true).unwrap();
    assert_eq!(x.matches("\tcall\tguard").count(), 1);
    assert_eq!(x.matches("\trestart\t").count(), 1);
}

#[test]
fn initial_selection_is_inside_the_child_budget_and_checks_its_own_preconditions() {
    let child = "fn hold(x:u8)->u8 requires {old==5} ensures {result==old}
        {state old:u8=5; let y=old;old=x;return y;}";
    let src = format!(
        "{child}
        fn pair(x:u8,c:bool)->u8 {{let q=step hold(x) restart if c;return q;}}
        entry pair deadline 1ms fallback 0;"
    );
    assert_eq!(
        run(&src, &["pair(9,false)", "pair(17,true)", "pair(12,true)"]),
        "5\n5\n5"
    );
    let trace = trace_calls(
        &src,
        &["pair(9,false)".into(), "pair(17,false)".into()],
        true,
    )
    .unwrap();
    assert!(trace.contains("\treset\t"), "{trace}");
    let no = compile(&src.replace(" restart if c", "")).unwrap();
    let yes = compile(&src).unwrap();
    let size = |p: &clockwing_lang::Program| p.instances[0].slots.len();
    assert!(size(&yes) > size(&no));
    let limited = src.replace(
        "->u8 requires",
        &format!("->u8 budget {} ops requires", size(&yes) - 1),
    );
    assert!(compile(&limited).unwrap_err().contains("budget"));
}

#[test]
fn structured_cells_and_invariants_keep_their_declared_shape() {
    let src = "
        struct Boxed { v: [u8;2], p: u8? }
        fn memory(x:u8)->Boxed
            ensures {result==data}
        {
            state data:Boxed=Boxed{v:[2,3],p:some(2)};
            invariant {data.p==some(data.v[0])}
            let saved=data;
            data=Boxed{v:[x,data.v[0]],p:some(x)};
            return saved;
        }
        fn run(x:u8,b:bool)->Boxed {
            let y=step memory(x) restart if b;
            return y;
        }";
    let observed = run(
        src,
        &[
            "run(7,false)",
            "run(8,false)",
            "run(9,true)",
            "run(11,false)",
        ],
    );
    let lines: Vec<_> = observed.lines().collect();
    assert_eq!(lines[0], lines[2]);
    assert!(
        lines[1].contains("[7, 2]") && lines[3].contains("[9, 2]"),
        "{observed}"
    );
    let bad = src.replace("p:some(2)", "p:some(3)");
    assert!(check_definitions(&bad)
        .unwrap_err()
        .contains("initial state"));
}
