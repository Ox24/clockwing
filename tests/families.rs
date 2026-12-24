use clockwing_lang::{
    analyze, check_definitions, compile,
    contract::examine,
    core::{Fault, Machine, Stamp},
    evaluate, format_source, inspect, test_program, trace_calls, wasm, Profile,
};

const CENTER: &str = include_str!("../programs/center.cw");
const HOST: &str = include_str!("../profiles/local.host");

fn centers(n: usize) -> String {
    CENTER
        .replace("entry center[4]", &format!("entry center[{n}]"))
        .replace("fallback [0; 4]", &format!("fallback [0; {n}]"))
}

#[test]
fn lengths_and_deadline_have_independent_boundaries() {
    test_program(CENTER, include_str!("../programs/center.cwt")).unwrap();
    let host = Profile::parse(HOST).unwrap();
    let mut cases = 0;
    for n in 1..=4 {
        let source = centers(n);
        let p = compile(&source).unwrap();
        assert_eq!(p.name, format!("center[{n}]"));
        assert_eq!(p.inputs.len(), n);
        assert_eq!(p.outputs.len(), n);
        assert_eq!(p.code.len(), [17, 35, 46, 57][n - 1]);
        let bound = analyze(&p, &host).response;
        assert_eq!(bound, [64, 100, 122, 144][n - 1]);
        let deadline = |time| compile(&source.replace("200us", &format!("{time}us"))).unwrap();
        assert!(deadline(bound).bind(&host).is_ok());
        assert!(deadline(bound - 1).bind(&host).is_err());
        let task = p.bind(&host).unwrap();
        let mut machine = Machine::new(&task);
        // All 65,536 signed pairs of bytes. For longer and shorter arrays,
        // take a product that includes both i16 endpoints and small negatives.
        let radix = if n == 2 { 256usize } else { 16 };
        for id in 0..radix.pow(n as u32) {
            let input: Vec<_> = (0..n)
                .map(|i| {
                    let v = (id / radix.pow(i as u32) % radix) as i32;
                    match (radix, v) {
                        (256, v) => v - 128,
                        (_, 0) => -32768,
                        (_, 15) => 32767,
                        _ => v - 8,
                    }
                })
                .collect();
            let bias = input.iter().sum::<i32>() / n as i32;
            let mut expected = [0; 128];
            for (i, &sample) in input.iter().enumerate() {
                expected[i * 4..(i + 1) * 4].copy_from_slice(&(sample - bias).to_le_bytes());
            }
            let frame = p.image(&input).unwrap();
            let reply = machine
                .prepare(&task, &frame, Stamp::default())
                .finish(u32::try_from(bound - 10).unwrap());
            assert_eq!(reply.fault, Fault::Ok);
            assert_eq!(reply.output, &expected, "values {input:?}");
            cases += 1;
        }
    }
    assert_eq!(cases, 135184);
}

#[test]
fn canonical_size_and_step_occurrence_choose_the_storage() {
    let source = "const WIDTH=10;
        fn previous[N in 9..=11](x:u8)->u8
        ensures{result==last} ensures{after(last)==x} {
            state last:u8=N;
            let old=last; last=x; return old;
        }
        fn group(a:u8,b:u8,c:u8)->[u8;3] {
            let x=step previous[9](a);
            let y=step previous[10](b);
            let z=step previous[010](c);
            return [x,y,z];
        }
        entry group every 1ms deadline 200us fallback [0;3];";
    let p = compile(source).unwrap();
    assert_eq!(p.states.len(), 3);
    let calls = [
        "previous[WIDTH](71)",
        "previous[9](32)",
        "previous[010](4)",
        "group(1,2,3)",
        "previous[11](78)",
        "group(4,5,6)",
        "previous[10](66)",
        "group(7,8,9)",
        "previous[09](0)",
    ]
    .map(String::from);
    assert_eq!(
        evaluate(source, &calls).unwrap(),
        "10\n9\n71\n[9, 10, 10]\n11\n[1, 2, 3]\n4\n[4, 5, 6]\n32"
    );
    let trace = trace_calls(source, &calls, true).unwrap();
    assert_eq!(trace.matches("\tsize\tN = 10").count(), 9);
    assert!(check_definitions(source)
        .unwrap()
        .contains("Includes every declared size"));
    let pretty = format_source(source).unwrap();
    assert_eq!(evaluate(source, &calls), evaluate(&pretty, &calls));
    assert_eq!(pretty, format_source(&pretty).unwrap());
    test_program(&pretty,"test history{expect previous[10](4)==10; expect previous[WIDTH](6)==4;} test isolated{expect previous[10](7)==10;}").unwrap();
}

#[test]
fn a_successful_entry_is_insufficient_for_a_library() {
    let source = "fn sample[N in 1..=4](xs:[u8;N])->u8
        ensures { N != 2 || result == xs[1 % N] } { return xs[0]; }
        entry sample[3] deadline 120us fallback 0;";
    check_definitions(source).unwrap();
    assert_eq!(
        evaluate(source, &["sample[3]([1,0,9])".into()]).unwrap(),
        "1"
    );
    assert!(examine(source, "sample[1]", 256)
        .unwrap()
        .contains("256 admitted"));
    let reason = examine(source, "sample[2]", 65536).unwrap_err();
    assert!(reason.contains("postcondition of sample[2]"), "{reason}");
    let call = reason.split_once("with ").unwrap().1;
    assert_eq!(call, "sample[2]([1, 0])");
    assert!(evaluate(source, &[call.into()])
        .unwrap_err()
        .contains("Postcondition"));
    // The unused invalid index is a static error, caught even before proving a contract.
    let bad = source.replace("return xs[0]", "return xs[1]");
    assert!(check_definitions(&bad).unwrap_err().contains("sample[1]"));
    assert!(inspect(&bad, true).is_err());
}

#[test]
fn size_is_static_and_does_not_change_the_guest_abi() {
    let host = Profile::parse(HOST).unwrap();
    for n in 1..=8 {
        let family = format!(
            "fn total[N in 1..=8](xs:[i16;N])->i32 {{
            var acc = 0;
            for x in xs {{acc += x;}}
            return acc/N;
        }}
        entry total[{n}] deadline 1ms fallback 0;"
        );
        let manual = format!(
            "fn total(xs:[i16;{n}])->i32 {{
            var acc = 0;
            for x in xs {{acc += x;}}
            return acc/{n};
        }}
        entry total deadline 1ms fallback 0;"
        );
        let p = compile(&family).unwrap();
        let q = compile(&manual).unwrap();
        assert_eq!(p.inputs.len(), n);
        assert_eq!(p.code.len(), q.code.len());
        assert_eq!(wasm(&p, &host).unwrap(), wasm(&q, &host).unwrap());
    }
}

#[test]
fn finite_bounds_are_checked_before_a_call_or_entry_is_instantiated() {
    let src = "fn pick[N in 2..=4](xs:[u8;N])->u8{return xs[N-1];}";
    let last = "fn length[N in 97..=128]()->u8{return N;}";
    assert_eq!(inspect(last, true).unwrap().lines().count(), 32);
    assert_eq!(evaluate(last, &["length[00128]()".into()]).unwrap(), "128");
    let limit = (0..4)
        .map(|k| last.replace("length", &format!("length{k}")))
        .collect::<String>();
    assert_eq!(inspect(&limit, true).unwrap().lines().count(), 128);
    assert!(check_definitions(&(limit + "fn extra()->u8{return 0;}"))
        .unwrap_err()
        .contains("128 functions"));
    for range in [
        "0..=1",
        "1..=33",
        "3..=1",
        "129..=129",
        "1..2",
        "1..=4294967295",
    ] {
        assert!(
            check_definitions(&src.replace("2..=4", range)).is_err(),
            "{range}"
        );
    }
    for call in [
        "pick([1,2])",
        "pick[1]([1])",
        "pick[5]([0;5])",
        "pick[2]([1])",
        "pick[N]([1,2])",
        "pick[1+1]([1,2,3])",
    ] {
        assert!(evaluate(src, &[call.into()]).is_err(), "{call}");
    }
    for suffix in [
        "entry pick deadline 1ms fallback 0;",
        "entry pick[1] deadline 1ms fallback 0;",
        "fn pick()->u8{return 0;}",
        "fn foo(k:u8)->u8{return pick[k]([1,2]);}",
        "const K=2;fn foo(K:u8)->u8{return pick[K]([K,K]);}",
    ] {
        assert!(
            check_definitions(&format!("{src} {suffix}")).is_err(),
            "{suffix}"
        );
    }
    let names = format!("{src} const N=3;fn reread()->u8{{return pick[N]([4,8,N]);}}");
    assert_eq!(evaluate(&names, &["reread()".into()]).unwrap(), "3");
    assert!(check_definitions(&src.replace("xs[N-1]", "pick[2]([2;2])")).is_err());
    assert!(check_definitions(&src.replace("return", "let N=2;return")).is_err());
    assert!(check_definitions(&src.replace("return", "N=2;return")).is_err());
}
