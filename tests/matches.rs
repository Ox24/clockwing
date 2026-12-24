use clockwing_lang::{
    analyze, check_definitions, compile,
    core::{Fault, Machine, Stamp},
    evaluate, format_source, test_program, trace_calls, Profile,
};

const SLOTS: &str = include_str!("../programs/slots.cw");

fn call(src: &str, expr: &str) -> String {
    evaluate(src, &[expr.into()]).unwrap()
}

#[test]
fn every_short_request_history_matches_two_independent_slots() {
    test_program(SLOTS, include_str!("../programs/slots.cwt")).unwrap();
    let host = Profile::parse(include_str!("../profiles/local.host")).unwrap();
    let p = compile(SLOTS).unwrap();
    let response = analyze(&p, &host).response;
    assert!(compile(&SLOTS.replace("500us", &format!("{response}us")))
        .unwrap()
        .bind(&host)
        .is_ok());
    assert!(
        compile(&SLOTS.replace("500us", &format!("{}us", response - 1)))
            .unwrap()
            .bind(&host)
            .is_err()
    );
    let task = p.bind(&host).unwrap();
    // 3 commands × 2 slots × 2 users (the endpoints). Check all four-step
    // histories, then force a late publication and inspect both slots.
    for seed in 0..12u32.pow(4) {
        let mut machine = Machine::new(&task);
        let mut owners = [None; 2];
        let mut digits = seed;
        for _ in 0..4 {
            let item = digits % 12;
            digits /= 12;
            let cmd = item % 3;
            let slot = (item / 3 % 2) as usize;
            let user = if item >= 6 { 255 } else { 0 };
            let row = p.image(&[cmd as i32, slot as i32, user]).unwrap();
            let reply = machine.prepare(&task, &row, Stamp::default()).finish(0);
            let owner = &mut owners[slot];
            match (cmd, *owner) {
                (0, None) => *owner = Some(user),
                (1, Some(v)) if user == v => *owner = None,
                _ => (),
            }
            assert_eq!(reply.fault, Fault::Ok);
            assert_eq!(reply.output[0], u8::from(owner.is_some()));
            assert_eq!(reply.output[1], owner.unwrap_or(0) as u8);
            assert!(reply.output[2..].iter().all(|v| *v == 0));
        }
        let late = machine
            .prepare(&task, &p.image(&[0, 0, 42]).unwrap(), Stamp::default())
            .finish(491);
        assert_ne!(late.fault, Fault::Ok);
        assert_eq!(late.output, &[0; 128]);
        for slot in 0..2 {
            let frame = machine
                .prepare(&task, &p.image(&[2, slot, 0]).unwrap(), Stamp::default())
                .finish(0);
            assert_eq!(frame.fault, Fault::Ok);
            assert_eq!(frame.output, &[0; 128]);
        }
    }
}

#[test]
fn every_order_selects_by_the_original_label_once() {
    let labels = [
        "E.A=>{t=E.B;v+=5;}",
        "E.B=>{t=E.C;v*=2;}",
        "E.C=>{t=E.A;v-=1;}",
    ];
    for [i, j, k] in [
        [0, 1, 2],
        [0, 2, 1],
        [1, 0, 2],
        [1, 2, 0],
        [2, 0, 1],
        [2, 1, 0],
    ] {
        let src = format!(
            "enum E{{A,B,C}} fn tag(x:E)->E {{return x;}}
            fn change(x:E)->i32 {{ var t=x; var v=2;
                match tag(t) {{{},{},{},}}
                return v*10+match t{{E.A=>1,E.B=>2,E.C=>3}};
            }}",
            labels[i], labels[j], labels[k]
        );
        for (x, y) in [("A", "72"), ("B", "43"), ("C", "11")] {
            let expr = format!("change(E.{x})");
            assert_eq!(call(&src, &expr), y);
            let trace = trace_calls(&src, &[expr], true).unwrap();
            assert_eq!(trace.matches("\tcall\ttag\n").count(), 1);
        }
    }
}

#[test]
fn payload_is_a_scoped_copy_and_the_continuation_has_its_own_locals() {
    let src = "fn pick(a:u8?)->u8 {
        var b=a;var r=0;
        match b {none=>{return 17;}, some(v)=>{b=none(u8);r=v;}}
        let v=5;assert b==none(u8);return if r==0{v}else{r};
    }";
    assert_eq!(call(src, "pick(none(u8))"), "17");
    assert_eq!(call(src, "pick(some(0))"), "5");
    assert_eq!(call(src, "pick(some(255))"), "255");
    for invalid in [
        src.replace("let v=5;", ""),
        src.replace("r=v;", "v=1;"),
        src.replace("return 17;", "return v;"),
        src.replace("b=none(u8);", "assert false;let r=0;"),
    ] {
        assert!(check_definitions(&invalid).is_err(), "{invalid}");
    }
}

#[test]
fn only_a_selected_arm_can_fail_even_in_a_skipped_parent() {
    let src = "enum E{One,Two,Other}
      fn need(x:u8)->u8 requires{x>0}{return x;}
      fn use_case(e:E,x:u8?)->u8 {
        match x {some(n)=>{
            match e{ E.One=>{return need(n);}, E.Two=>{assert n>0;}, E.Other=>{} }
            return n;
        }, none=>{return 6;}}
      }";
    for e in ["One", "Two", "Other"] {
        assert_eq!(call(src, &format!("use_case(E.{e},none(u8))")), "6");
        assert_eq!(call(src, &format!("use_case(E.{e},some(1))")), "1");
        let zero = format!("use_case(E.{e},some(0))");
        if e == "Other" {
            assert_eq!(call(src, &zero), "0");
        } else {
            assert!(evaluate(src, &[zero]).unwrap_err().contains("Assertion"));
        }
    }
}

#[test]
fn loop_transfers_in_both_kinds_of_arms() {
    let src = "enum Move{Count,Skip,Stop,Done}
        fn walk(xs:[Move?;3])->i32{
            var total=0;
            for x in xs{
                match x{
                    none=>{continue;},
                    some(v)=>{match v{
                        Move.Stop=>{break;},Move.Done=>{return total;},
                        Move.Count=>{total+=1;},Move.Skip=>{continue;},
                    }},
                }
                total+=3;
            }
            return total+100;
        }";
    let args = [
        "none(Move)",
        "some(Move.Count)",
        "some(Move.Skip)",
        "some(Move.Stop)",
        "some(Move.Done)",
    ];
    for seed in 0..125 {
        let mut total = 100;
        let xs = [seed % 5, seed / 5 % 5, seed / 25];
        for i in xs {
            match i {
                1 => total += 4,
                3 => break,
                4 => {
                    total -= 100;
                    break;
                }
                _ => continue,
            }
        }
        let expr = format!("walk([{}])", xs.map(|i| args[i]).join(","));
        assert_eq!(call(src, &expr), total.to_string(), "{expr}");
    }
}

#[test]
fn incomplete_duplicate_mixed_or_unreachable_cases_are_rejected() {
    for body in [
        "match t{}return 1;",
        "match t{E.A=>{}}return 1;",
        "match t{E.A=>{},E.A=>{}}return 1;",
        "match t{E.A=>{},F.B=>{}}return 1;",
        "match t{F.A=>{},F.B=>{}}return 1;",
        "match t{E.A=>0,E.B=>{}}return 1;",
        "match t{E.A=>{return 0;},E.B=>{}}",
        "match t{E.A=>{return 0;},E.B=>{return 3;}}return 1;",
        "match t{E.A=>{break;},E.B=>{}}return 1;",
        "match t{E.A=>{let m=1;},E.B=>{return 2;}}return m;",
        "match some(3){none=>{}}return 1;",
        "match t{some(n)=>{},none=>{}}return 1;",
    ] {
        let source = format!("enum E{{A,B}} enum F{{A,B}} fn bad(t:E)->u8{{{body}}}");
        assert!(check_definitions(&source).is_err(), "{body}");
    }
    let empty = "enum E{A,B}fn ok(t:E)->u8{match t{E.A=>{},E.B=>{},}return 0;}";
    let out = format_source(empty).unwrap();
    assert!(
        out.contains("E.A => {},\n        E.B => {},\n    }\n    return 0;"),
        "{out}"
    );
    assert_eq!(format_source(&out).unwrap(), out);
    check_definitions(&out).unwrap();
}
