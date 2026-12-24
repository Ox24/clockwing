use clockwing_lang::{
    analyze, check_definitions, compile,
    contract::examine,
    core::{Fault, Machine, Stamp},
    evaluate, test_program, trace_calls, Profile,
};
const PREFIX: &str = include_str!("../programs/prefix.cw");

#[test]
fn one_static_cost_for_every_prefix_even_the_empty_one() {
    test_program(PREFIX, include_str!("../programs/prefix.cwt")).unwrap();
    let host = Profile::parse(include_str!("../profiles/local.host")).unwrap();
    let program = compile(PREFIX).unwrap();
    assert_eq!(program.code.len(), 67);
    assert_eq!(analyze(&program, &host).response, 164);
    let at = compile(&PREFIX.replace("200us", "164us")).unwrap();
    assert!(at.bind(&host).is_ok());
    let beyond = compile(&PREFIX.replace("200us", "163us")).unwrap();
    assert!(beyond.bind(&host).is_err());
    let task = program.bind(&host).unwrap();
    let mut m = Machine::new(&task);
    for seed in 0..16_usize.pow(4) {
        let v: [i32; 4] = std::array::from_fn(|i| match (seed >> (4 * i)) & 15 {
            0 => -32768,
            15 => 32767,
            k => k as i32 - 8,
        });
        for stop in 0..=4 {
            let frame = program.image(&[v[0], v[1], v[2], v[3], stop]).unwrap();
            let reply = m.prepare(&task, &frame, Stamp::default()).finish(154);
            assert_eq!(reply.fault, Fault::Ok);
            let mut expected = [0u8; 128];
            for i in 0..stop as usize {
                expected[i * 4..(i + 1) * 4]
                    .copy_from_slice(&v[..=i].iter().sum::<i32>().to_le_bytes());
            }
            assert_eq!(reply.output, &expected, "values {v:?} stop {stop}");
        }
    }
    let trace = trace_calls(
        PREFIX,
        &["prefix([1,2,3,4],0)".into(), "prefix([1,2,3,4],3)".into()],
        true,
    )
    .unwrap();
    assert_eq!(trace.matches("\tfor\t").count(), 3);
    assert!(evaluate(PREFIX, &["prefix([0;4],5)".into()]).is_err());
}

#[test]
fn signed_endpoints_are_snapshots_and_may_select_no_items() {
    let source="type Span=int[-3..=4];
        struct Summary { work:i32, sum:i32, positive:bool, zero:bool }
        fn fold(a:Span,b:Span)->Summary {
            var left=a; var right=b;
            var work=0;
            for k in left..right {
                left=3; right=-2;
                work+=1;
            }
            return Summary{work,sum:sum k in a..b{k},positive:all k in a..b{k>0},zero:any k in a..b{k==0}};
        }";
    check_definitions(source).unwrap();
    let mut calls = vec![];
    let mut expected = vec![];
    for a in -3..=4 {
        for b in -3..=4 {
            calls.push(format!("fold({a},{b})"));
            let count = (b - a).max(0);
            let sum = (a + b - 1) * count / 2;
            let positive = count == 0 || a > 0;
            let zero = a <= 0 && 0 < b;
            expected.push(format!(
                "Summary {{ work: {count}, sum: {sum}, positive: {positive}, zero: {zero} }}"
            ));
        }
    }
    assert_eq!(evaluate(source, &calls).unwrap(), expected.join("\n"));
}

#[test]
fn only_selected_positions_can_require_a_callee_or_stage_a_write() {
    let source = "type Count=int[0..=4];
        fn use_value(x:u8)->u8 requires {x!=0} {return x;}
        fn collect(xs:[u8;4],n:Count)->i32 {
            state last:u8=9;
            let old=last;
            for i in 0..n {last=use_value(xs[i]);}
            return old;
        }
        fn total(xs:[u8;4],n:Count)->i32 {
            return sum i in 0..n {use_value(xs[i])};
        }";
    let args = [
        "collect([8,1,0,0],2)",
        "collect([0;4],0)",
        "collect([5,4,0,0],3)",
        "collect([0;4],0)",
        "total([0;4],0)",
        "total([2,4,0,0],2)",
        "total([2,4,0,0],4)",
    ];
    let t = trace_calls(source, &args.map(String::from), true).unwrap();
    let finished = t
        .lines()
        .filter_map(|s| s.split_once("\t0\t").map(|(_, r)| r))
        .filter(|s| !s.starts_with("call"))
        .collect::<Vec<_>>();
    assert_eq!(
        finished,
        [
            "commit\tcollect = 9",
            "commit\tcollect = 1",
            "reset\tcollect · Assertion",
            "commit\tcollect = 9",
            "commit\ttotal = 0",
            "commit\ttotal = 6",
            "reset\ttotal · Assertion"
        ]
    );
    assert_eq!(t.matches("\tcall\tuse_value").count(), 10);
}

#[test]
fn transfers_in_selected_slices_skip_the_rest() {
    let source = "type N=int[0..=4];
        fn process(xs:[u8;4],left:N,right:N)->i32 {
            var out=0;
            for i in left..right {
                if xs[i]==0 {break;}
                if xs[i]==1 {continue;}
                if xs[i]==2 {return out+100;}
                out+=xs[i];
            }
            return out;
        }";
    for a in 0..=4 {
        for b in 0..=4 {
            let mut cases = Vec::new();
            let mut expected = Vec::new();
            for seed in 0..256 {
                let v: [i32; 4] = std::array::from_fn(|i| (seed >> (2 * i)) & 3);
                let mut n = 0;
                for value in v.into_iter().take(b).skip(a) {
                    match value {
                        0 => break,
                        1 => continue,
                        2 => {
                            n += 100;
                            break;
                        }
                        x => n += x,
                    }
                }
                cases.push(format!("process({v:?},{a},{b})"));
                expected.push(n.to_string());
            }
            assert_eq!(evaluate(source, &cases).unwrap(), expected.join("\n"));
        }
    }
}

#[test]
fn narrow_extreme_signed_bounds_do_not_overflow_the_compiler() {
    let source = "fn edge(lo:int[-2147483648..=-2147483646],hi:int[2147483645..=2147483647])->i32 {
        return sum i in -2147483648..lo {1} + sum j in hi..2147483647 {1};
    }";
    assert_eq!(
        evaluate(
            source,
            &[
                "edge(-2147483648,2147483647)".into(),
                "edge(-2147483646,2147483645)".into()
            ]
        )
        .unwrap(),
        "0\n4"
    );
    for bad in [
        "-2147483648..hi",
        "lo..2147483647",
        "0..0",
        "2147483647..lo",
        "true..3",
        "0..[1]",
    ] {
        assert!(
            check_definitions(&source.replace("-2147483648..lo", bad)).is_err(),
            "{bad}"
        );
    }
    let mut s =
        "fn count(n:int[0..=3])->i32 ensures {result==n} {return sum i in 0..n {1};}".to_string();
    assert!(examine(&s, "", 4).unwrap().contains("4 admitted"));
    s = s.replace("{1};", "{2};");
    assert!(examine(&s, "", 4).unwrap_err().contains("count(1)"));
}
