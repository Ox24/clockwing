use clockwing_lang::{
    analyze, compile,
    core::{Fault, Machine, Stamp},
    evaluate, schedule, Profile, Release,
};

const FRAMES: &str = include_str!("../programs/frames.cw");
const FILTER: &str = include_str!("../programs/filter.cw");
const PACKETS: &str = include_str!("../programs/packets.cw");
const LIB: &str = include_str!("../programs/library.cw");
const DISPATCH: &str = include_str!("../programs/dispatch.cw");
const BLEND: &str = include_str!("../programs/blend.cw");

fn eval(text: &str, calls: &[&str]) -> String {
    evaluate(
        text,
        &calls.iter().map(|x| x.to_string()).collect::<Vec<_>>(),
    )
    .unwrap()
}
fn host() -> Profile {
    Profile::parse(include_str!("../profiles/local.host")).unwrap()
}
fn rejects(text: &str, reason: &str) {
    let error = compile(text).unwrap_err();
    assert!(error.contains(reason), "expected {reason}, got {error}");
}

#[test]
fn pure_functions_run_without_deadlines_io_or_a_host() {
    assert_eq!(
        eval(
            LIB,
            &[
                "taxi(Point {x: 1, y: 3}, Point {x: 4, y: -3})",
                "nearest(Point {x:0,y:0},Point{x:3,y:9},Point{x:2,y:-2})",
                "taxi(Point {y: 32767,x: -32768}, Point {x: 32767,y: -32768})"
            ]
        ),
        "9\nPoint { x: 2, y: -2 }\n131070"
    );
    rejects(LIB, "function library");
    assert!(evaluate(LIB, &["taxi(1,2)".into()]).is_err());
    assert!(evaluate(LIB, &["taxi(Point{x:0,x:0},Point{x:1,y:2})".into()]).is_err());
}

#[test]
fn release_contracts_are_separate_from_computation() {
    let p = compile(FRAMES).unwrap();
    assert_eq!(p.release, Release::Every);
    for (mode, release, sep) in [
        ("", Release::Call, 200),
        ("every 1ms", Release::Every, 1000),
        ("sporadic 2ms", Release::Sporadic, 2000),
    ] {
        let text = FRAMES.replace("every 1ms", mode);
        let q = compile(&text).unwrap();
        assert_eq!(p.code, q.code);
        assert_eq!((q.release, q.period), (release, sep));
        assert_eq!(q.fresh, 200);
        assert_eq!(
            eval(&text, &["summarize([-4, 6, 8, 1])"]),
            "Stats { low: -4, high: 8, mean: 2 }"
        );
        assert_eq!(schedule(&[(q, host())]).is_ok(), release == Release::Every);
    }
    let h = host();
    let response = analyze(&p, &h).response;
    assert!(analyze(
        &compile(&FRAMES.replace("200us", &format!("{response}us"))).unwrap(),
        &h
    )
    .require()
    .is_ok());
    assert!(analyze(
        &compile(&FRAMES.replace("200us", &format!("{}us", response - 1))).unwrap(),
        &h
    )
    .require()
    .is_err());
    for trigger in ["every 100us", "sporadic 199us"] {
        rejects(&FRAMES.replace("every 1ms", trigger), "deadline exceeds");
    }
    rejects(&FRAMES.replace("1ms", "5000s"), "duration");
    rejects(&FRAMES.replace("1ms", "1"), "time needs");
    let mut shifted = host();
    shifted.phase = 15;
    assert!(analyze(&compile(PACKETS).unwrap(), &shifted)
        .require()
        .is_err());
    for age in [115, 116, 125] {
        let p = compile(&PACKETS.replace("160us", &format!("160us fresh {age}us"))).unwrap();
        let report = analyze(&p, &h);
        assert_eq!(report.response, 116);
        assert_eq!(report.require().is_ok(), age >= 116);
    }
}

#[test]
fn arrays_records_and_data_dependent_indices() {
    let src = "route(Packet{tag:2, urgent:false, bytes:64}, [1,2,64,5])";
    assert_eq!(eval(PACKETS,&[src,&src.replace("64,5","63,5"),&src.replace("false","true")]),
               "Decision { queue: 4, accepted: true }\nDecision { queue: 0, accepted: false }\nDecision { queue: 1, accepted: true }");
    let dyn_write = "fn store(xs: [u8; 3], index: int[0..=2], x: u8) -> [u8; 3] {
        var ys = xs;
        ys[index] = x;
        return ys;
    } entry store deadline 50us fallback [0; 3];";
    assert_eq!(
        eval(dyn_write, &["store([1,2,3],0,4)", "store([1,2,3],2,5)"]),
        "[4, 2, 3]\n[1, 2, 5]"
    );
    rejects(&dyn_write.replace("0..=2", "0..=3"), "index range");
    rejects(&PACKETS.replace("0..=3", "-1..=3"), "index range");
    rejects(
        &PACKETS.replace("accepted: false", "bad: false"),
        "missing field",
    );
    assert_eq!(
        eval(
            BLEND,
            &[
                "blend([1,2,3,4],[4,3,2,1],255)",
                "blend([1,2,3,4],[4,3,2,1],0)"
            ]
        ),
        "[1, 2, 3, 4]\n[4, 3, 2, 1]"
    );
    assert_eq!(
        eval(
            DISPATCH,
            &[
                "choose([Job{ready:true, due:65535};4])",
                "choose([Job{ready:false,due:3};4])"
            ]
        ),
        "0\n4"
    );
}

#[test]
fn persistent_arrays_call_budget_and_transaction_rollback() {
    assert_eq!(
        eval(
            FILTER,
            &[
                "filter(8)",
                "filter(0)",
                "filter(0)",
                "filter(0)",
                "filter(0)"
            ]
        ),
        "1\n3\n3\n1\n0"
    );
    let p = compile(FILTER).unwrap();
    let helper = p.functions.iter().find(|f| f.name == "smooth").unwrap();
    let used = helper.end - helper.start;
    assert!(used > 0 && used <= 24);
    compile(&FILTER.replace("24 ops", &format!("{used} ops"))).unwrap();
    rejects(
        &FILTER.replace("24 ops", &format!("{} ops", used - 1)),
        "over its budget",
    );
    let t = p.bind(&host()).unwrap();
    let mut m = Machine::new(&t);
    let sample = p.image(&[8]).unwrap();
    assert_eq!(
        m.prepare(&t, &sample, Stamp::default()).finish(20).fault,
        Fault::Ok
    );
    assert_eq!(&m.state()[..4], &[8, 0, 0, 0]);
    let frame = m.prepare(&t, &sample, Stamp::default()).finish(p.deadline);
    assert_eq!(frame.fault, Fault::Late);
    assert_eq!(p.outputs[0].1.read(frame.output), 0);
    assert_eq!(&m.state()[..4], &[0, 0, 0, 0]);
}

const BRANCH: &str = "fn positive(x: i16) -> i16 requires { x > 0 } ensures { result > 0 } {
    return x;
}
fn gate(x: i16, useIt: bool) -> i16 {
    state last: i16 = 5;
    if !useIt { return last; }
    last = positive(x);
    return last;
}
entry gate sporadic 5ms deadline 300us fallback -1;";

#[test]
fn guarded_calls_and_early_returns_are_transactional() {
    let p = compile(BRANCH).unwrap();
    assert_eq!(
        eval(
            BRANCH,
            &["gate(-2,false)", "gate(7,true)", "gate(-2,false)"]
        ),
        "5\n7\n7"
    );
    let t = p.task(0);
    let mut m = Machine::new(&t);
    let image = p.image(&[-2, 1]).unwrap();
    let r = m.prepare(&t, &image, Stamp::default()).finish(0);
    assert_eq!(r.fault, Fault::Assertion);
    assert_eq!(p.outputs[0].1.read(r.output), -1);
    assert_eq!(m.state()[0], 5);
    let guarded = BRANCH.replace(
        "last = positive(x);",
        "last = if x > 0 { positive(x) } else { 0 };",
    );
    assert_eq!(eval(&guarded, &["gate(-2,true)", "gate(1,true)"]), "0\n1");
}

#[test]
fn malformed_programs_and_non_total_computations_are_rejected() {
    let entry = "entry test deadline 1ms fallback 0;";
    let base = |body: &str| format!("fn test(x: u8) -> i32 {{ {body} }} {entry}");
    for (body, diagnostic) in [
        ("let n = 0; n += x; return n;", "immutable"),
        (
            "return if x >= 0 { 10/x } else { 0 };",
            "divisor may be zero",
        ),
        ("while x > 0 { } return x;", "unbounded"),
        (
            "var n = 0; for i in 0..x { n += i; } return n;",
            "128 possible positions",
        ),
        ("for i in 0..129 { } return 0;", "128 possible positions"),
        ("for i in 0..2 { return i; }", "loop fallthrough"),
        (
            "var n = x; for i in 0..128 { n += x + 1; } return n;",
            "256 instructions",
        ),
        (
            "for i in 0..100 {for j in 0..100 {}} return x;",
            "8,192 steps",
        ),
        ("for i in 0..4 {let n = i;} return n;", "unknown value"),
        ("return test(x);", "recursion"),
        ("var n: u8 = x; n += 1; return n;", "escapes"),
        ("let v = [x; 4000000000];return v[0];", "array exceeds"),
        ("return 2147483647 + x;", "overflow"),
        ("if x > 0 {return 2;}", "both paths"),
        ("state x: u8 = 0; return x;", "duplicate"),
        ("let y = x;", "needs a return"),
        ("return true;", "mismatch"),
        ("return if true { x } else { false };", "different types"),
        ("return 42; assert false;", "unreachable"),
    ] {
        rejects(&base(body), diagnostic)
    }
    rejects(
        &format!("fn test(x:[i16;33])->i16 {{return x[0];}} {entry}"),
        "128 bytes",
    );
    rejects(
        &base("state history:[u8;17] = [0;17];return x;"),
        "16 scalar cells",
    );
    rejects(
        &base(&format!("return {}x{};", "(".repeat(60), ")".repeat(60))),
        "nesting",
    );
}

const STREAM: &str = include_str!("../programs/stream.cw");

#[test]
fn nominal_cases_and_exhaustive_matching() {
    assert_eq!(
        eval(
            STREAM,
            &[
                "receive(Event.Data, 1)",
                "receive(Event.Restart, 254)",
                "receive(Event.Data, 255)",
                "receive(Event.Data, 0)",
                "receive(Event.Data, 2)",
                "receive(Event.Timeout, 50)"
            ]
        ),
        "Status.Gap\nStatus.Accepted\nStatus.Accepted\nStatus.Accepted\nStatus.Gap\nStatus.Waiting"
    );
    for bad in [
        "receive(0,0)",
        "receive(Status.Accepted,0)",
        "receive(Event.Wrong,0)",
    ] {
        assert!(evaluate(STREAM, &[bad.into()]).is_err());
    }
    for (before, after, why) in [
        (
            "Event.Timeout => Status.Waiting,",
            "",
            "non-exhaustive match",
        ),
        (
            "Event.Timeout => Status.Waiting,",
            "Event.Data => Status.Waiting,",
            "duplicate case",
        ),
        (
            "Event.Timeout => Status.Waiting,",
            "Status.Waiting => Status.Waiting,",
            "one enum",
        ),
        (
            "fallback Status.Waiting",
            "fallback Event.Data",
            "invalid fallback",
        ),
        ("match event", "match seq", "same declaration"),
        (
            "event != Event.Timeout",
            "event != Status.Waiting",
            "same declaration",
        ),
        (
            "event != Event.Timeout",
            "event > Event.Data",
            "same declaration",
        ),
        ("return status;", "return 2;", "return from"),
        (
            "Event.Restart => Status.Accepted",
            "Event.Restart => Event.Data",
            "different types",
        ),
        (
            "Data, Restart, Timeout",
            "Data, Data, Timeout",
            "duplicate case",
        ),
        ("seq + 1", "seq + Event.Data", "same declaration"),
    ] {
        rejects(&STREAM.replace(before, after), why);
    }
    let alias = "enum Channel { A, B } type Lane = Channel;
      fn toggle(x: Lane) -> Channel {
        state y: Channel = Lane.B;
        y = match x { Lane.B => Channel.A, Channel.A => Lane.B };
        return y;
      }
      entry toggle deadline 75us fallback Channel.B;";
    assert_eq!(
        eval(alias, &["toggle(Channel.A)", "toggle(Lane.B)"]),
        "Channel.B\nChannel.A"
    );
    rejects(&alias.replace("match x", "match y + 1"), "same declaration");
    rejects(
        &alias.replace("return y;", "return [x, y][x];"),
        "expected an integer",
    );
    let bare =
        "enum Kind { Single } fn echo(k: Kind) -> Kind { return match k { Kind.Single => k }; }";
    assert_eq!(eval(bare, &["echo(Kind.Single)"]), "Kind.Single");
}

#[test]
fn whole_module_checks_include_definitions_outside_the_selected_entry() {
    let bad = "fn unused(x: u8) -> u8 { return x + 1; }";
    let good = "fn id(x: u8) -> u8 { return x; }";
    let mixed = format!("{good} {bad} entry id deadline 1ms fallback 0;");
    assert_eq!(eval(&mixed, &["id(7)"]), "7");
    let error = clockwing_lang::check_definitions(&mixed).unwrap_err();
    assert!(error.contains("unused") && error.contains("escapes"));
    assert!(clockwing_lang::check_definitions(LIB)
        .unwrap()
        .contains("nearest"));
    assert!(
        clockwing_lang::check_definitions(&mixed.replace("entry id", "entry missing")).is_err()
    );
}

#[test]
fn loop_bound_is_an_obligation_not_a_silent_truncation() {
    let source = include_str!("../programs/varint.cw");
    let p = compile(source).unwrap();
    let task = p.task(0);
    let mut m = Machine::new(&task);
    for value in 0..=65535i32 {
        let input = p.image(&[value]).unwrap();
        let reply = m.prepare(&task, &input, Stamp::default()).finish(0);
        assert_eq!(reply.fault, Fault::Ok);
        let at = |i: usize| p.outputs[i].1.read(reply.output);
        let size = at(3) as usize;
        assert_eq!(
            size,
            if value < 128 {
                1
            } else if value < 16384 {
                2
            } else {
                3
            }
        );
        let mut decoded = 0;
        for i in 0..3 {
            let x = at(i);
            assert_eq!(x >= 128, i + 1 < size);
            if i >= size {
                assert_eq!(x, 0)
            }
            decoded |= (x & 127) << (7 * i);
        }
        assert_eq!(decoded, value);
    }
    let short = source.replace("limit 2", "limit 1");
    assert_eq!(
        eval(&short, &["encode(16383)"]),
        "Encoded { bytes: [255, 127, 0], used: 2 }"
    );
    let err = evaluate(&short, &["encode(16384)".into()]).unwrap_err();
    assert!(err.contains("Assertion"), "{err}");
    rejects(&short.replace("limit 1", "limit 0"), "while limit");
    rejects(&short.replace("limit 1", ""), "unbounded");
    let inactive = "fn f(n: u8) -> i32 {
        var i=0;
        if n<4 { while i<n limit 3 { assert i<n; i+=1; } }
        return i;
    }";
    assert_eq!(
        eval(inactive, &["f(0)", "f(2)", "f(3)", "f(255)"]),
        "0\n2\n3\n0"
    );
}

#[test]
fn recoverable_errors_are_values_including_signed_overflow() {
    let source = include_str!("../programs/channel.cw");
    let p = compile(source).unwrap();
    let task = p.task(0);
    let mut machine = Machine::new(&task);
    let edges = [
        i32::MIN,
        i32::MIN + 1,
        -65536,
        -2,
        -1,
        0,
        1,
        2,
        65536,
        i32::MAX - 1,
        i32::MAX,
    ];
    let mut run = |x: i32, y: i32, index: i32| {
        let input = p.image(&[index, x, x, x, x, y]).unwrap();
        let reply = machine.prepare(&task, &input, Stamp::default()).finish(0);
        let expected = if (0..4).contains(&index) {
            x.checked_div(y)
        } else {
            None
        };
        assert_eq!(reply.fault, Fault::Ok);
        assert_eq!(p.outputs[0].1.read(reply.output), expected.is_some() as i32);
        assert_eq!(p.outputs[1].1.read(reply.output), expected.unwrap_or(0));
    };
    for x in edges {
        for y in edges {
            for i in [-32768, -1, 0, 1, 2, 3, 4, 32767] {
                run(x, y, i);
            }
        }
    }
    for x in -128..128 {
        for y in -128..128 {
            run(x, y, (x + y).rem_euclid(4));
        }
    }
    assert_eq!(
        eval(
            source,
            &[
                "channel(3,[7,5,4,3],0)",
                "channel(3,[7,5,4,3],5)",
                "channel(-1,[7,5,4,3],1)"
            ]
        ),
        "none\nsome(0)\nnone"
    );
}

#[test]
fn option_payload_scope_shape_and_state() {
    let src = "struct Pixel { value:u8 }
        fn take(index:i16,xs:[Pixel;2])->Pixel? {return get(xs,index);}
        fn remember(x:Pixel?)->u8? {
            state last:u8?=none(u8);
            let prev=last;
            last=match x {some(p)=>some(p.value),none=>none(u8)};
            return prev;
        }
        fn inspect(a:u8??)->i32 {
            return match a {
                none=>-1,
                some(b)=>match b {some(x)=>x,none=>-2},
            };
        }
        entry remember deadline 1ms fallback none(u8);";
    assert_eq!(
        eval(
            src,
            &[
                "take(-1,[Pixel{value:3},Pixel{value:5}])",
                "take(1,[Pixel{value:3},Pixel{value:5}])",
                "remember(some(Pixel{value:9}))",
                "remember(none(Pixel))",
                "remember(none(Pixel))",
                "inspect(none(u8?))",
                "inspect(some(none(u8)))",
                "inspect(some(some(0)))"
            ]
        ),
        "none\nsome(Pixel { value: 5 })\nnone\nsome(9)\nnone\n-1\n-2\n0"
    );
    rejects(
        &src.replace("none=>none(u8)", "none=>some(p.value)"),
        "unknown value",
    );
    rejects(
        &src.replace("some(p)=>some(p.value)", "some(x)=>some(1)"),
        "duplicate binding",
    );
    rejects(
        &src.replace("some(p.value)", "some(x.payload)"),
        "unknown record field",
    );
    rejects(
        &src.replace("none=>none(u8)", "none=>none(bool)"),
        "different types",
    );
    rejects(
        &src.replace("fallback none(u8)", "fallback 0"),
        "invalid fallback",
    );
    rejects(&src.replace("none=>none(u8)", "none=>some(256)"), "escapes");
    assert!(evaluate(src, &["remember(some(0))".into()]).is_err());
}

#[test]
fn test_groups_are_typed_isolated_and_fail_on_the_wrong_kind_of_refusal() {
    use clockwing_lang::test_program;
    let suite = "test start { expect filter(8) == 1; expect filter(0) == 3; }
                 test again { expect filter(0) == 0; }";
    let log = test_program(FILTER, suite).unwrap();
    assert!(log.contains("ok · again · 1 check\n") && log.contains("2 tests passed · 3 checks"));
    let item = "test demo { refuse positive(0); }";
    assert!(test_program(BRANCH, item)
        .unwrap()
        .contains("1 test passed · 1 check ·"));
    for (case, expected) in [
        ("test bad { refuse gate(-1,true); }", "got Assertion"),
        ("test bad { refuse positive(1); }", "got 1"),
        ("test bad { expect positive(0) == 0; }", "got Precondition"),
        ("test bad { refuse missing(0); }", "no function named"),
        ("test bad { refuse positive(-32769); }", "argument"),
        (
            "test bad { expect positive(1) == true; }",
            "invalid expected",
        ),
        (
            "test bad {\n expect positive(4) == 5; }",
            "test bad · line 2 · positive",
        ),
        ("test bad { expect positive(1) == 1 + 1; }", "literal"),
        ("test bad { expect positive(1) = 1; }", "=="),
        ("test bad { refuse positive(0) }", ";"),
        ("test bad { }", "no expectations"),
        (
            "test a { refuse positive(-1); } test a { refuse positive(-1); }",
            "duplicate test",
        ),
        ("", "at least one"),
    ] {
        let why = test_program(BRANCH, case).unwrap_err();
        assert!(why.contains(expected), "{case} — {why}");
    }
    assert!(test_program(
        &format!("fn broken(x:u8)->u8 {{return x+1;}} {BRANCH}"),
        item
    )
    .unwrap_err()
    .contains("broken"));
}

#[test]
fn test_values_consume_the_whole_option_before_the_next_field() {
    let source = "struct Pair { choice: u8??, other: u8 }
        fn select(i: i16, x: u8?) -> Pair {
            return Pair { choice: get([x;2], i), other: 42 };
        }";
    let test = "test nested {
        expect select(-1,some(9)) == Pair { choice: none(u8?), other: 42 };
        expect select(0,none(u8)) == Pair { choice: some(none(u8)), other: 42 };
        expect select(1,some(0)) == Pair { choice: some(some(0)), other: 42 };
    }";
    use clockwing_lang::test_program;
    test_program(source, test).unwrap();
    for (from, to) in [
        ("none(u8?)", "some(none(u8))"),
        ("other: 42", "other: 0"),
        ("some(some(0))", "some(none(u8))"),
    ] {
        assert!(test_program(source, &test.replacen(from, to, 1)).is_err());
    }
}

#[test]
fn branches_refine_bounds_without_changing_the_active_value() {
    let source = "
    fn lookup(i:i16, xs:[u8;4]) -> u8? {
        if i < 0 || i >= len(xs) { return none(u8); }
        return some(xs[i]);
    }
    fn ninth(n:u8) -> i32 { return if n == 0 { 0 } else { 9 / n }; }
    fn smaller(x:i16)->i8 {
        if -128 <= x && x < 128 { return x; }
        return 0;
    }
    fn successor(x:i32) -> i32 { return if x==2147483647 {x} else {x+1}; }
    fn predecessor(x:i32) -> i32 { return if x==-2147483648 {x} else {x-1}; }
    fn mark(i:u8)->u8 requires { i<4 } { return [1,2,3,4][i]; }
    fn table(i:u8) -> u8 { assert i < 4; return [9,8,7,6][i]; }
    fn down(n:int[0..=4])->int[0..=0] {
        var i:u8=n;
        while i>0 limit 4 { i-=1; }
        return i;
    }
    fn inverse(i:i16) -> i32 {
        if !(i >= 0) {return 100/i;}
        return if i>0 { 100/i } else { 0 };
    }
    ";
    clockwing_lang::check_definitions(source).unwrap();
    assert_eq!(eval(source, &[
        "lookup(-1,[1,2,3,4])", "lookup(3,[1,2,3,4])","lookup(4,[1,2,3,4])",
        "ninth(0)","ninth(3)","smaller(-129)","smaller(-128)","smaller(127)","smaller(128)",
        "successor(2147483647)","successor(-2147483648)","predecessor(-2147483648)","predecessor(0)",
        "mark(0)","table(3)","down(0)","down(4)","inverse(-20)","inverse(0)","inverse(1)"]),
        "none\nsome(4)\nnone\n0\n3\n0\n-128\n127\n0\n2147483647\n-2147483647\n-2147483648\n-1\n1\n6\n0\n0\n-5\n0\n100");
    for (call, why) in [("mark(4)", "Precondition"), ("table(4)", "Assertion")] {
        assert!(evaluate(source, &[call.into()]).unwrap_err().contains(why));
    }
}

#[test]
fn short_circuit_logic_guards_calls_and_dynamic_access() {
    let source = "
    fn active(i:u8) -> bool requires { i > 0 } { return i < 5; }
    fn all(i:u8) -> bool { return i>0 && active(i); }
    fn either(i:u8) -> bool { return i==0 || active(i); }
    fn byte(i:i16, a:[u8;4])->bool { return i>=0 && i<len(a) && a[i] != 0; }
    fn either_way(i:u8)->bool {return (i == 0 || active(i)) && i<10; }
    fn must_call(i:u8)->bool {return i==0 && active(i); }
    fn must_call_too(i:u8)->bool {return i!=0 || active(i); }
    ";
    assert_eq!(
        eval(
            source,
            &[
                "all(0)",
                "all(1)",
                "all(5)",
                "either(0)",
                "either(5)",
                "either_way(0)",
                "byte(-1,[1;4])",
                "byte(2,[1;4])",
                "byte(3,[0;4])",
                "byte(4,[1;4])"
            ]
        ),
        "false\ntrue\nfalse\ntrue\nfalse\ntrue\nfalse\ntrue\nfalse\nfalse"
    );
    for expr in ["must_call(0)", "must_call_too(0)"] {
        assert!(evaluate(source, &[expr.into()])
            .unwrap_err()
            .contains("Assertion"));
    }
}

#[test]
fn narrowings_never_escape_their_scope_or_survive_reassignment() {
    for body in [
        "if x<3 {let i=x;} return a[x];",
        "if x<3 || x>4 {return a[x];} return 0;",
        "if x<=3 {return a[x];} return 0;",
        "var i=x; if i<3 {i=x;return a[i];}return 0;",
        "if x>0 && x<3 { return 0; }return a[x];",
        "if x>=3 {return a[x];}return 0;",
        "if x==0 {return 1/x;}return 0;",
        "return if x==0 {a[0]}else{a[x]};",
    ] {
        let text = format!("fn f(x:u8)->i32 {{let a=[1,2,3];{body}}}");
        let err = clockwing_lang::check_definitions(&text).unwrap_err();
        assert!(
            err.contains("index range") || err.contains("divisor"),
            "{body} — {err}"
        );
    }
}

#[test]
fn literal_arguments_do_not_invalidate_guarded_helpers() {
    let source = "fn ratio(x:u8)->i32 { return if x==0 {0}else{100/x}; }
    fn caller(y:u8)->i32 { return ratio(0)+ratio(2)+ratio(y); }
    fn field(i:i16)->u8 { if i<0 || i>=2 {return 9;} return [4,5][i]; }
    fn edge(y:u8)->u8 {return field(-1);}";
    clockwing_lang::check_definitions(source).unwrap();
    assert_eq!(
        eval(source, &["caller(0)", "caller(2)", "edge(0)"]),
        "50\n100\n9"
    );
}

const MOTION: &str = include_str!("../programs/motion.cw");

#[test]
fn explicit_stateful_steps_allocate_separate_owners_and_commit_together() {
    let p = compile(MOTION).unwrap();
    assert_eq!(p.states, ["dx.previous", "dy.previous"]);
    assert_eq!(p.instances.len(), 2);
    for (i, c) in p.instances.iter().enumerate() {
        assert_eq!(c.cells, i..i + 1);
        for slot in c.slots.clone() {
            assert_eq!(p.owner(slot).unwrap().path, c.path)
        }
    }
    clockwing_lang::test_program(MOTION, include_str!("../programs/motion.cwt")).unwrap();
    let task = p.task(0);
    let mut m = Machine::new(&task);
    let args = p.image(&[7, -9]).unwrap();
    assert_eq!(
        m.prepare(&task, &args, Stamp::default()).finish(0).fault,
        Fault::Ok
    );
    assert_eq!(&m.state()[..2], &[7, -9]);
    let fail = m
        .prepare(&task, &p.image(&[2, 3]).unwrap(), Stamp::default())
        .finish(p.deadline + 1);
    assert_eq!(fail.fault, Fault::Late);
    assert_eq!(&m.state()[..2], &[0, 0]);
    let gated = MOTION.replacen(
        "ensures { result",
        "requires { sample >= 0 } ensures { result",
        1,
    );
    let g = compile(&gated).unwrap();
    let gt = g.task(0);
    let mut machine = Machine::new(&gt);
    let reply = machine.prepare(&gt, &args, Stamp::default()).finish(0);
    assert_eq!(reply.fault, Fault::Assertion);
    assert_eq!(&machine.state()[..2], &[0, 0]);
}

const NESTED: &str = include_str!("../projects/banks.cw");

#[test]
fn nested_instances_keep_parent_and_child_addresses_distinct() {
    let p = compile(NESTED).unwrap();
    assert_eq!(
        p.states,
        [
            "other",
            "left.held",
            "left.a.last",
            "left.b.last",
            "right.held",
            "right.a.last",
            "right.b.last"
        ]
    );
    assert_eq!(
        eval(NESTED, &["banks(1,2)", "banks(7,8)", "banks(21,22)"]),
        "[[3, 3], [3, 3]]\n[[1, 9], [2, 9]]\n[[7, 1], [8, 2]]"
    );
    let mut touched = 0;
    for (pc, op) in p.code.iter().enumerate() {
        use clockwing_lang::core::Op;
        if let Op::Old(i) | Op::Next(i, _) = op {
            let name = &p.states[*i as usize];
            if let Some(owner) = p.owner(pc) {
                assert!(name.starts_with(&format!("{}.", owner.path)));
                assert!(owner.cells.contains(&(*i as usize)));
            } else {
                assert_eq!(name, "other")
            }
            touched += 1;
        }
    }
    assert_eq!(touched, 14);
}

#[test]
fn state_is_explicit_and_never_advanced_under_an_implicit_condition() {
    for (before, after, why) in [
        ("let dx = step", "let dx =", "owns state"),
        ("let dx = step", "var dx = step", "top level"),
        (
            "let dx = step",
            "if p.x==0 { return Motion {dx:0,dy:0}; } let dx=step",
            "exactly once",
        ),
        (
            "let dx = step",
            "if p.x==0 {let u=step difference(p.x);} let dx=step",
            "top level",
        ),
        (
            "let dx = step",
            "for i in 0..2 {let u=step difference(p.x);} let dx=step",
            "top level",
        ),
        (
            "step difference(p.x)",
            "step difference(p.x)+1",
            "direct call",
        ),
        ("step difference(p.x)", "step missing(p.x)", "unknown step"),
        ("let dy", "let dx", "duplicate binding"),
    ] {
        rejects(&MOTION.replace(before, after), why)
    }
    let pure="fn f(x:u8)->u8 {return x;} fn g(x:u8)->u8 {let n=step f(x);return n;} entry g deadline 1ms fallback 0;";
    rejects(pure, "no state");
    rejects(&NESTED.replace("step pair(x)", "pair(x)"), "owns state");
    let full = "fn track(x:u8)->u8{ state a:[u8;9]=[0;9];a[0]=x;return a[1];}
        fn pair(x:u8)->u8{let a=step track(x);let b=step track(x);return a;}
        entry pair deadline 1ms fallback 0;";
    rejects(full, "16 scalar cells");
}

#[test]
fn signed_remainder_obeys_truncating_division_and_precedence_without_wrap() {
    for d in [
        i32::MIN,
        -2147483647,
        -65536,
        -256,
        -3,
        -1,
        1,
        2,
        127,
        65536,
        i32::MAX,
    ] {
        let source = format!(
            "fn rem(x:i32)->i32 {{ return x % {d}; }} entry rem deadline 500us fallback 0;"
        );
        let p = compile(&source).unwrap();
        let task = p.task(0);
        let mut m = Machine::new(&task);
        let mut n: u32 = 9;
        for i in 0..8192 {
            n = n.wrapping_mul(1664525).wrapping_add(1013904223);
            let x = match i {
                0 => i32::MIN,
                1 => i32::MIN + 1,
                2 => -1,
                3 => 0,
                4 => 1,
                5 => i32::MAX,
                6 => d,
                _ => n as i32,
            };
            let input = p.image(&[x]).unwrap();
            let reply = m.prepare(&task, &input, Stamp::default()).finish(0);
            assert_eq!(reply.fault, Fault::Ok);
            assert_eq!(
                i64::from(p.outputs[0].1.read(reply.output)),
                i64::from(x) % i64::from(d),
                "{x} % {d}"
            );
        }
    }
    let source = "
    fn f(x:i16,d:int[1..=4])->i32{var n=x;n%=d;return n;}
    fn g(x:u8)->i32{return 1+2*x%7*3;}
    fn at(xs:[u8;4],k:u16)->u8 {return xs[k%4];}
    fn signed(x:i16,d:int[-42..=-2])->i32 {return x%d;}";
    clockwing_lang::check_definitions(source).unwrap();
    assert_eq!(
        eval(
            source,
            &[
                "f(-7,4)",
                "f(7,4)",
                "g(8)",
                "at([3,5,7,9],65535)",
                "signed(-11,-3)"
            ]
        ),
        "-3\n3\n7\n9\n-2"
    );
    for bad in [
        "fn f(x:i16,y:u8)->i16{return x%y;}",
        "fn f(x:u8)->u8{return x%0;}",
        "fn f(x:i32,y:int[1..=5])->i32{return x%y;}",
        "fn f(x:u8)->i32{return x%false;}",
        "fn f(x:i16)->u8{return [3,7][x%2];}",
    ] {
        assert!(clockwing_lang::check_definitions(bad).is_err(), "{bad}");
    }
}
