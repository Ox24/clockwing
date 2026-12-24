use clockwing_lang::{
    analyze, check_definitions, compile,
    core::{Fault, Machine, Stamp},
    evaluate, format_source, inspect, test_program, wasm, Profile,
};
const SOURCE: &str = include_str!("../programs/segments.cw");
const HOST: &str = include_str!("../profiles/local.host");

#[test]
fn arithmetic_in_every_bound_is_checked_before_an_executable_exists() {
    let values = [
        i32::MIN,
        i32::MIN + 1,
        -65536,
        -46341,
        -10,
        -3,
        -1,
        0,
        1,
        2,
        7,
        46340,
        46341,
        65536,
        i32::MAX - 1,
        i32::MAX,
    ];
    for a in values.map(i64::from) {
        for b in values.map(i64::from) {
            for (op, result) in [
                ("+", a.checked_add(b)),
                ("-", a.checked_sub(b)),
                ("*", a.checked_mul(b)),
                ("/", a.checked_div(b)),
                ("%", a.checked_rem(b)),
            ] {
                let expr = format!("({a}) {op} ({b})");
                let init = format!("const Z={expr};fn z()->i32{{return Z;}}");
                let bounds = format!("fn z()->int[{expr}..={expr}]");
                if let Some(v) = result.and_then(|n| i32::try_from(n).ok()) {
                    let got = evaluate(&init, &["z()".into()]).unwrap();
                    assert_eq!(got, v.to_string(), "{init}");
                    check_definitions(&format!("{bounds}{{return {v};}}")).unwrap();
                } else {
                    assert!(check_definitions(&init).is_err(), "{expr}");
                    assert!(
                        check_definitions(&format!("{bounds}{{return 0;}}")).is_err(),
                        "{expr}"
                    );
                }
            }
        }
    }
}

#[test]
fn prefix_lengths_and_empty_spans_match_independent_slices() {
    let profile = Profile::parse(HOST).unwrap();
    let report = inspect(SOURCE, false).unwrap();
    for n in 1..=4 {
        let cap = 4 + 6 * n;
        let ty = if n == 1 {
            "u8".to_string()
        } else {
            format!("int[0..={}]", 255 * n)
        };
        assert!(report.contains(&format!(
            "offsets[{n}](sizes: [u8; {n}]) -> [{ty}; {}] budget {cap} ops",
            n + 1
        )));
    }
    assert!(check_definitions(&SOURCE.replace("4 + 6 * N", "4 + 5 * N"))
        .unwrap_err()
        .contains("over its budget"));
    assert_eq!(
        test_program(SOURCE, include_str!("../programs/segments.cwt"))
            .unwrap()
            .lines()
            .count(),
        4
    );
    let p = compile(SOURCE).unwrap();
    assert_eq!(p.code.len(), 106);
    assert_eq!(analyze(&p, &profile).response, 242);
    let exact = compile(&SOURCE.replace("300us", "200 + 7 * 6us")).unwrap();
    assert!(exact.bind(&profile).is_ok());
    let refused = compile(&SOURCE.replace("300us", "(242 - 1)us")).unwrap();
    assert!(refused.bind(&profile).is_err());
    let task = p.bind(&profile).unwrap();
    let mut m = Machine::new(&task);
    let domain = [0, 1, 2, 7, 126, 127, 254, 255];
    let mut seen = 0;
    for seed in 0..8_usize.pow(4) {
        let sizes: [i32; 4] = std::array::from_fn(|i| domain[(seed >> (3 * i)) & 7]);
        let total = sizes.iter().sum::<i32>();
        for index in 0..4 {
            let start = sizes[..index].iter().sum::<i32>();
            let stop = sizes[..=index].iter().sum::<i32>();
            for available in [
                0,
                start,
                stop,
                (total - 1).max(0),
                total,
                (total + 1).min(1020),
                1020,
            ] {
                let mut expected = [0; 128];
                if total <= available {
                    expected[0] = 1;
                    expected[1..5].copy_from_slice(&start.to_le_bytes());
                    expected[5..9].copy_from_slice(&stop.to_le_bytes());
                }
                let input = p
                    .image(&[
                        sizes[0],
                        sizes[1],
                        sizes[2],
                        sizes[3],
                        index as i32,
                        available,
                    ])
                    .unwrap();
                let reply = m.prepare(&task, &input, Stamp::default()).finish(232);
                assert_eq!(reply.fault, Fault::Ok);
                assert_eq!(
                    reply.output, &expected,
                    "values {sizes:?}, index {index}, available {available}"
                );
                seen += 1;
            }
        }
    }
    assert_eq!(seen, 114688);
    // A type violation and an absent result are distinct outcomes.
    assert!(evaluate(SOURCE, &["segment[2]([1,1],2,2)".into()]).is_err());
    assert_eq!(
        evaluate(SOURCE, &["segment[ITEMS-2]([1,1],1,1)".into()]).unwrap(),
        "none"
    );
}

#[test]
fn signed_constants_and_named_lengths_apply_to_nested_initializers() {
    let source = "
        const WEIGHTS = [1,3,3,1];
        const HALF = len(WEIGHTS)/2;
        const LOW = -HALF;
        struct Pair{a:[i8; HALF+1], b:int[LOW..=HALF]?}
        const PAIR = Pair{a:[2*HALF-1; len(WEIGHTS)-1], b:some(-(HALF+0))};
        fn saved[N in HALF-1..=len(WEIGHTS)](a:int[LOW..=HALF])->Pair {
            state last:Pair=Pair{a:[N*2; HALF+1], b:some(-HALF)};
            let before=last;
            last=Pair{a:PAIR.a,b:some(a)};
            return before;
        }
        entry saved[HALF+1] every HALF*2ms deadline (HALF+1)*40us fresh 200 / 2us fallback PAIR;";
    let pretty = format_source(source).unwrap();
    assert_eq!(format_source(&pretty).unwrap(), pretty);
    let p = compile(&pretty).unwrap();
    assert_eq!((p.period, p.deadline, p.fresh), (4000, 120, 100));
    assert_eq!(p.states.len(), 5);
    assert_eq!(evaluate(&pretty,&["saved[2+1](1)".into(),"saved[3](0)".into(),"saved[2](-2)".into()]).unwrap(),
        "Pair { a: [6, 6, 6], b: some(-2) }\nPair { a: [3, 3, 3], b: some(1) }\nPair { a: [4, 4, 4], b: some(-2) }");
    let host = Profile::parse(HOST).unwrap();
    let manual = source
        .replace("HALF*2ms", "4000us")
        .replace("(HALF+1)*40us", "120us")
        .replace("200 / 2us", "100us")
        .replace("entry saved[HALF+1]", "entry saved[3]")
        .replace("len(WEIGHTS)/2", "2")
        .replace("= -HALF", "= -2")
        .replace("a:[2*HALF-1; len(WEIGHTS)-1]", "a:[3;3]");
    assert_eq!(
        wasm(&p, &host).unwrap(),
        wasm(&compile(&manual).unwrap(), &host).unwrap()
    );
}

#[test]
fn reject_invalid_operands_even_if_the_final_result_would_fit() {
    for bad in [
        "2147483647+1-1",
        "-(-2147483648)+(-1)",
        "(-2147483648/-1)%1",
        "1/(2-2)",
        "2%0",
        "len(1)",
        "len(B)",
        "A",
        "B",
        "A+1",
        "(1==1)",
        "word()",
        "len(A)+len(K)",
        "0*K",
    ] {
        let header = "const A=[1,2];const B=true;fn word()->i32{return 1;}";
        let src = format!("{header} const K:i32={bad};");
        assert!(check_definitions(&src).is_err(), "{src}");
        let ty = format!("{header} fn z()->int[{bad}..=2]{{return 1;}}");
        assert!(check_definitions(&ty).is_err(), "{ty}");
    }
    // A full-width time literal is still permitted. Compound expressions
    // use checked signed operations, including the first operand.
    let timed =
        |time: &str| format!("fn one()->u8{{return 1;}} entry one deadline {time}us fallback 0;");
    assert_eq!(compile(&timed("4294967295")).unwrap().deadline, u32::MAX);
    for time in [
        "2147483648-1",
        "4294967295+1",
        "-1",
        "(0)",
        "0/0",
        "4294967296",
    ] {
        assert!(check_definitions(&timed(time)).is_err(), "{time}");
    }
    let deep = format!("{}1{}", "(".repeat(33), ")".repeat(33));
    assert!(check_definitions(&timed(&deep)).is_err());
    let error = check_definitions("const A = 42 / (1 - 1);fn f()->i32{return A;}").unwrap_err();
    assert!(
        error.contains("line 1 column 14") && error.contains("zero"),
        "{error}"
    );
}

#[test]
fn constant_declarations_do_not_evaluate_runtime_calls_or_test_expectations() {
    let source = "const FACTOR=2*4;fn pos(x:i32)->i32{return x;}";
    assert_eq!(evaluate(source, &["pos(FACTOR)".into()]).unwrap(), "8");
    assert!(evaluate(source, &["pos(2*4)".into()]).is_err());
    assert!(test_program(source, "test bad {expect pos(8)==2*4;}").is_err());
    assert!(check_definitions(&(source.to_owned() + "const Z=pos(3);")).is_err());
    assert!(check_definitions("fn word(x:u8)->u8{let a=[0;x+1];return a[0];}").is_err());
    assert!(check_definitions("fn word(x:[u8;2])->u8{let a=[0;len(x)];return a[0];}").is_err());
}

#[test]
fn function_bodies_and_contracts_share_one_lexical_environment() {
    for f in [
        "fn f()->u8{return K;}",
        "fn f()->u8 requires{K>0}{return 3;}",
        "fn f()->u8 ensures{result==K}{return 3;}",
        "fn f()->u8{if K==0{return 0;}return 3;}",
        "fn f()->u8{assert K==3;return 3;}",
        "fn f()->u8{var n=0;for i in 0..K{n+=1;}return n;}",
    ] {
        let late =
            format!("{f}\nconst K=3;fn g()->u8{{return f();}}entry g deadline 200us fallback K;");
        let error = check_definitions(&late).unwrap_err();
        assert!(error.contains("constant 'K' is declared later"), "{error}");
        assert!(compile(&late).is_err());
        assert!(evaluate(&late, &["g()".into()]).is_err());
        let early =
            format!("const K=3;\n{f}fn g()->u8{{return f();}}entry g deadline 200us fallback K;");
        assert_eq!(evaluate(&early, &["g()".into()]).unwrap(), "3");
    }
    let legal = "const START=7;
      fn a[N in 1..=3]()->u8 ensures{result==START+N}{return START+N;}
      fn b(N:u8)->u8{return N;}
      const N=17;
      fn g()->u8{return a[3]()+N;}";
    assert_eq!(evaluate(legal, &["g()".into()]).unwrap(), "27");
    assert_eq!(evaluate(legal, &["b(N)".into()]).unwrap(), "17");
    assert_eq!(evaluate(legal, &["b(2)".into()]).unwrap(), "2");
}
