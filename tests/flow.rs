use clockwing_lang::{
    analyze, check_definitions, compile,
    contract::examine,
    core::{Fault, Machine, Stamp},
    evaluate, test_program, Profile,
};

const SOURCE: &str = include_str!("../programs/search.cw");

#[test]
fn first_match_all_32768_argument_tuples_and_original_deadline() {
    let h = Profile::parse(include_str!("../profiles/local.host")).unwrap();
    let p = compile(SOURCE).unwrap();
    assert_eq!((p.code.len(), p.shared_literals), (97, 35));
    assert_eq!(analyze(&p, &h).response, 224);
    assert_eq!(30 + 2 * (p.code.len() + p.shared_literals), 294);
    let at = compile(&SOURCE.replace("250us", "224us")).unwrap();
    assert!(at.bind(&h).is_ok());
    let beyond = compile(&SOURCE.replace("250us", "223us")).unwrap();
    assert!(beyond.bind(&h).is_err());
    test_program(SOURCE, include_str!("../programs/search.cwt")).unwrap();
    let task = p.bind(&h).unwrap();
    let mut m = Machine::new(&task);
    for seed in 0..32768 {
        let xs: [i32; 5] = std::array::from_fn(|i| (seed >> (i * 3)) & 7);
        let expected = xs[..4].iter().position(|v| *v == xs[4]);
        let frame = m
            .prepare(&task, &p.image(&xs).unwrap(), Stamp::default())
            .finish(214);
        assert_eq!(frame.fault, Fault::Ok);
        assert_eq!(frame.output[0], u8::from(expected.is_some()));
        assert_eq!(frame.output[1], expected.unwrap_or(0) as u8);
        assert!(frame.output[2..].iter().all(|v| *v == 0));
    }
    assert!(examine(SOURCE, "", 32768)
        .unwrap()
        .contains("32768 admitted"));
    // The test key still occurs in the array. Formally require the *first* such key.
    let later = SOURCE.replace("0..len(xs)", "1..len(xs)");
    assert!(evaluate(&later, &["find([1,1,1,1],1)".to_string()])
        .unwrap_err()
        .contains("Postcondition"));
}

#[test]
fn continue_break_and_return_in_one_loop_preserve_exactly_the_visited_prefix() {
    let source = r#"
    fn process(xs:[i8;4])->i32 {
        var n=0;
        for x in xs {
            if x == -1 { continue; }
            if x == -2 { break; }
            if x == -3 { return n; }
            n+=x;
        }
        return n+1000;
    }
    entry process deadline 1ms fallback 0;
    "#;
    let p = compile(source).unwrap();
    let task = p.task(0);
    let mut m = Machine::new(&task);
    for seed in 0..4096 {
        let xs: [i32; 4] = std::array::from_fn(|i| ((seed >> (3 * i)) & 7) - 3);
        let mut expected = 1000;
        for x in xs {
            match x {
                -3 => {
                    expected -= 1000;
                    break;
                }
                -2 => break,
                -1 => continue,
                _ => expected += x,
            }
        }
        let reply = m
            .prepare(&task, &p.image(&xs).unwrap(), Stamp::default())
            .finish(0);
        assert_eq!(reply.fault, Fault::Ok);
        assert_eq!(p.outputs[0].1.read(reply.output), expected, "{xs:?}");
    }
}

fn call(src: &str, expr: &str) -> String {
    evaluate(src, &[expr.into()]).unwrap()
}

#[test]
fn nested_break_only_leaves_the_enclosing_loop_and_return_leaves_both() {
    let src = "fn nest(x:u8)->i32{
        var v=0;
        for i in 0..2 {
            for j in 0..2 {
                if i+j==x {break;}
                if x==3 {return v;}
                v+=1;
            }
            v+=10;
        }
        return v;
    }";
    for (x, want) in [(0, 22), (1, 21), (2, 23), (3, 0), (4, 24)] {
        assert_eq!(call(src, &format!("nest({x})")), want.to_string());
    }
}

#[test]
fn terminating_a_while_does_not_evaluate_a_skipped_obligation() {
    let s = "fn next(n:u8)->bool requires {n!=1} {return true;}
    fn step_until(x:u8)->i32 {
        var n=0;
        while next(n) limit 2 {
            n+=1;
            if x==0 {break;}
            if x==1 {return 8;}
            continue;
        }
        return n;
    }";
    assert_eq!(call(s, "step_until(0)"), "1");
    assert_eq!(call(s, "step_until(1)"), "8");
    assert!(evaluate(s, &["step_until(2)".into()])
        .unwrap_err()
        .contains("Assertion"));
    let live = s.replace("requires {n!=1}", "");
    assert!(evaluate(&live, &["step_until(2)".into()])
        .unwrap_err()
        .contains("Assertion"));
    let one = s.replace("limit 2", "limit 1");
    assert_eq!(call(&one, "step_until(0)"), "1");
    assert_eq!(call(&one, "step_until(1)"), "8");
}

#[test]
fn only_visited_calls_and_assertions_are_obligations() {
    let src = "fn valid(x:u8)->u8 requires {x>0} {return x;}
        fn run(xs:[u8;3])->i32 {
            var n=0;
            for x in xs {
                if x==1 {break;}
                if x==2 {continue;}
                assert x!=5;
                n+=valid(x);
            }
            return n;
        }";
    for (expression, want) in [
        ("run([2,4,2])", "4"),
        ("run([1,0,5])", "0"),
        ("run([6,1,5])", "6"),
    ] {
        assert_eq!(call(src, expression), want);
    }
    for expression in ["run([2,0,1])", "run([5,1,0])"] {
        assert!(evaluate(src, &[expression.into()])
            .unwrap_err()
            .contains("Assertion"));
    }
}

#[test]
fn state_is_atomic_across_an_early_return() {
    let s = "fn visit(stop:u8)->u8 {
        state value:u8=0;
        for i in 0..3 {
            value=i;
            if i==stop {return i;}
        }
        value=4;
        return value;
    }
    entry visit deadline 500us fallback 255;";
    let p = compile(s).unwrap();
    let task = p.task(0);
    let mut m = Machine::new(&task);
    for (x, end, want, state) in [
        (1, 100, 1, 1),
        (3, 100, 4, 4),
        (2, 501, 255, 0),
        (2, 200, 2, 2),
    ] {
        let r = m
            .prepare(&task, &p.image(&[x]).unwrap(), Stamp::default())
            .finish(end);
        assert_eq!(r.output[0], want);
        assert_eq!(m.state()[0], state);
    }
}

#[test]
fn loops_do_not_install_implicit_returns_or_accept_out_of_scope_exits() {
    for body in [
        "break;",
        "continue;",
        "for x in [1] {return x;}",
        "for i in 0..1 {break; return 3;} return 0;",
        "for i in 0..1 {if x==0 {break;} else {continue;} assert false;} return x;",
        "while true limit 2 {continue;}",
        "for i in 0..1 {if x==1 {return true;}} return 0;",
        "for i in 0..1 {if x==0 {break;}} return i;",
        "if x==0 {return 1;} else {for j in 0..2 {return 2;}}",
    ] {
        let source = format!("fn bad(x:u8)->i32 {{ {body} }}");
        assert!(check_definitions(&source).is_err(), "{body}");
    }
}

#[test]
fn literal_reuse_has_function_scope_even_at_the_same_call_site() {
    let source = "fn offset(x:u8)->i32{return x+7-7;}
        fn test_offsets(x:u8)->i32{return offset(x)+7+offset(x)+7;}
        entry test_offsets deadline 1ms fallback 0;";
    let p = compile(source).unwrap();
    let constants = p
        .code
        .iter()
        .filter(|op| matches!(op, clockwing_lang::core::Op::Const(7)))
        .count();
    assert_eq!(constants, 3);
    assert_eq!(p.shared_literals, 3);
    assert_eq!(call(source, "test_offsets(3)"), "20");
    assert_eq!(
        p.functions[1].end - p.functions[1].start,
        p.functions[2].end - p.functions[2].start
    );
}

#[test]
fn an_advance_only_disappears_when_nothing_can_observe_it() {
    // At a single nesting level we have both a non-terminal advance
    // and a terminal one. The former still protects the suffix.
    let src = "fn mix(xs:[u8;3])->i32 {
        var total=0;
        for x in xs {
            if x==0 { continue; } else { total+=1; }
            if x==1 { continue; }
            total+=10;
        }
        return total;
    }
    entry mix deadline 1ms fallback 0;";
    let p = compile(src).unwrap();
    let task = p.task(0);
    let mut m = Machine::new(&task);
    for seed in 0..64 {
        let xs: [i32; 3] = std::array::from_fn(|i| (seed >> (2 * i)) & 3);
        let expected = xs
            .iter()
            .map(|x| match x {
                0 => 0,
                1 => 1,
                _ => 11,
            })
            .sum::<i32>();
        let r = m
            .prepare(&task, &p.image(&xs).unwrap(), Stamp::default())
            .finish(0);
        assert_eq!(r.fault, Fault::Ok);
        assert_eq!(p.outputs[0].1.read(r.output), expected, "{xs:?}");
    }
    let nested = "fn both(x:u8)->i32 {
        var v=0;
        for i in 0..2 {
            if x==i { if x==0 {continue;} v+=20; }
            v+=1;
        }
        return v;
    }";
    assert_eq!(call(nested, "both(0)"), "1");
    assert_eq!(call(nested, "both(1)"), "22");
    let bad = "fn invalid(x:u8)->u8 {for i in 0..1 {continue;continue;}return x;}";
    assert!(check_definitions(bad).is_err());
}
