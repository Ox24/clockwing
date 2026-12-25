use clockwing_lang::core::Op;
use clockwing_lang::{
    analyze, check_definitions, compile, evaluate, failing_test, format_source, simulate,
    test_program, wasm, Profile, Program,
};

const PULSE: &str = include_str!("../projects/pulse/pulse.cw");
const WINDOWS: &str = include_str!("../projects/pulse/windows.cw");
const HOST: &str = include_str!("../profiles/local.host");
const PLUS: &str = "shared fn twice(x:i8) -> i16 {return x+x;}";

fn entry(source: &str, expression: &str) -> Program {
    let source = format!(
        "{source}
        fn pair(x:i8,y:i8,g:bool) -> [i16;2] {{return {expression};}}
        entry pair deadline 500us fallback [0;2];"
    );
    compile(&source).unwrap_or_else(|e| panic!("{expression} · {e}"))
}

fn assertions(p: &Program) -> usize {
    p.code
        .iter()
        .filter(|op| matches!(op, Op::Assert(_)))
        .count()
}

#[test]
fn frame_power_crosses_two_call_paths_and_preserves_every_check() {
    let ordinary = PULSE.replace("shared fn", "fn");
    let plain = compile(&ordinary).unwrap();
    let shared = compile(PULSE).unwrap();
    let h = Profile::parse(HOST).unwrap();
    assert_eq!(PULSE, format_source(PULSE).unwrap());
    assert_eq!(plain.code.len(), 82);
    assert_eq!(shared.code.len(), 58);
    assert_eq!(shared.reused, 24);
    assert_eq!(plain.reused, 0);
    for p in [&plain, &shared] {
        assert_eq!(assertions(p), 8);
        assert!(p.states.is_empty());
        assert_eq!(p.functions.len(), 11);
        assert_eq!(p.outputs.len(), 3);
        assert_eq!(p.lines.len(), p.code.len());
        assert!(p.code.iter().any(|op| matches!(op, Op::Ensure(_))));
    }
    for source in [PULSE, &ordinary] {
        test_program(source, include_str!("../projects/pulse/pulse.cwt")).unwrap();
    }
    let costs = shared
        .functions
        .iter()
        .filter(|c| c.name.ends_with(".power"))
        .map(|c| c.end - c.start)
        .collect::<Vec<_>>();
    assert_eq!(costs, [7, 7, 7, 7, 1, 1, 1, 1]);
    let detail = "82 requested · 24 reused · 58 retained operations";
    assert!(check_definitions(PULSE).unwrap().contains(detail));
    assert!(shared.listing().contains(detail));
    assert!(analyze(&shared, &h).display(&shared, &h).contains(detail));
    assert_eq!(analyze(&shared, &h).response, 146);
    assert_eq!(analyze(&plain, &h).response, 194);
    shared.bind(&h).unwrap();
    assert!(plain.bind(&h).is_err());
    let short = compile(&PULSE.replace("146us", "145us")).unwrap();
    assert!(short.bind(&h).is_err());
    let extended = compile(&ordinary.replace("146us", "194us")).unwrap();
    extended.bind(&h).unwrap();
    let a = wasm(&shared, &h).unwrap();
    let b = wasm(&extended, &h).unwrap();
    assert!(a.len() < b.len());
    let sim = simulate(PULSE, &h, include_str!("../projects/pulse/pulse.cwr")).unwrap();
    let results = sim.summary.lines().collect::<Vec<_>>();
    assert!(results[1].contains("Ok · Pulse { energy: 131072, peak: 32768, burst: false }"));
    assert!(results[2]
        .contains("Late (fallback, state reset) · Pulse { energy: 0, peak: 0, burst: false }"));
    assert!(results[4].contains("Ok · Pulse { energy: 0, peak: 0, burst: false }"));
}

#[test]
fn large_sliding_windows_have_a_logical_and_a_physical_limit() {
    let plain = WINDOWS.replace("shared fn", "fn");
    assert!(compile(&plain).unwrap_err().contains("exceeds 256"));
    let p = compile(WINDOWS).unwrap();
    assert_eq!(
        (p.code.len() + p.reused, p.reused, p.code.len()),
        (542, 294, 248)
    );
    assert_eq!(assertions(&p), 64);
    assert_eq!(p.inputs.len(), 30);
    assert_eq!(p.outputs.len(), 8);
    assert_eq!(p.functions.len(), 65);
    test_program(WINDOWS, include_str!("../projects/pulse/windows.cwt")).unwrap();
    let host = Profile::parse(HOST).unwrap();
    p.bind(&host).unwrap();
    assert_eq!(analyze(&p, &host).response, 526);
    let oversize = WINDOWS.replace("assert p >= 0;", "assert p >= 0; assert p >= 0;");
    assert!(compile(&oversize).unwrap_err().contains("exceeds 256"));
    let wasteful = "shared fn sum16(x:i8) -> i16 {return sum j in 0..16 { x };}
        fn run(x:i8) -> i32 {return sum i in 0..65 { sum16(x) };}
        entry run deadline 2ms fallback 0;";
    let err = compile(wasteful).unwrap_err();
    assert!(err.contains("1,024 operations before sharing"), "{err}");
}

#[test]
fn expansion_and_register_limits_are_inclusive_and_independent() {
    // For n invocations of an m-term sum and two ordinary 75-term
    // reductions, the two counts are mn + 151 and m + n + 150.
    let at = |m, n| {
        format!(
            "shared fn term(x:i8) -> i16 {{ return sum j in 0..{m} {{ x }}; }}
             fn run(x:i8) -> i32 {{
                 let a = sum k in 0..{n} {{ term(x) }};
                 let b = sum k in 0..75 {{ x }};
                 let c = sum k in 0..75 {{ x }};
                 return a + b + c;
             }}
             entry run deadline 542us fallback 0;"
        )
    };
    let src = at(9, 97);
    let p = compile(&src).unwrap();
    let map = p.slot_map();
    assert_eq!((map.len(), p.code.len(), p.reused), (1024, 256, 768));
    assert_eq!(map.last(), Some(&255));
    let host = Profile::parse(HOST).unwrap();
    p.bind(&host).unwrap();
    assert_eq!(analyze(&p, &host).response, 542);
    assert!(!wasm(&p, &host).unwrap().is_empty());
    assert_eq!(evaluate(&src, &["run(-128)".into()]).unwrap(), "-130944");
    assert_eq!(evaluate(&src, &["run(127)".into()]).unwrap(), "129921");
    assert_eq!(compile(&at(8, 98)).unwrap().code.len(), 256);
    assert!(compile(&at(8, 99)).unwrap_err().contains("exceeds 256"));
    assert_eq!(compile(&at(11, 79)).unwrap().code.len(), 240);
    let over = compile(&at(19, 46)).unwrap_err();
    assert!(over.contains("1,024 operations before sharing"), "{over}");
}

#[test]
fn matching_values_require_matching_arguments_guards_and_function_identity() {
    assert_eq!(entry(PLUS, "[twice(x),twice(x)]").reused, 1);
    assert_eq!(entry(PLUS, "[twice(x),twice(y)]").reused, 0);
    assert_eq!(
        entry(&PLUS.replace("shared ", ""), "[twice(x),twice(x)]").reused,
        0
    );
    let two = format!("{PLUS} shared fn more(x:i8) -> i16 {{return x+x;}}");
    assert_eq!(entry(&two, "[twice(x),more(x)]").reused, 0);
    assert_eq!(entry(PLUS, "[if g {twice(x)} else {twice(x)},0]").reused, 0);
    assert_eq!(
        entry(
            PLUS,
            "if g {[twice(x),twice(x)]} else {[twice(x),twice(x)]}"
        )
        .reused,
        2
    );
    let renamed = "module A { export shared fn twice(x:i8)->i16 {return x+x;} }
        import A.twice as double; import A.twice;";
    assert_eq!(entry(renamed, "[double(x),twice(x)]").reused, 1);
    let family = "shared fn twice[N in 1..=2](x:i8)->i16 {return x+x;}";
    assert_eq!(entry(family, "[twice[1](x),twice[2](x)]").reused, 0);
    assert_eq!(entry(family, "[twice[2](x),twice[2](x)]").reused, 1);
}

#[test]
fn variable_names_can_still_be_shared_and_formatting_is_stable() {
    let old = "fn shared(shared:i8) -> i8 { let alias = shared; return alias; }";
    assert_eq!(evaluate(old, &["shared(-11)".into()]).unwrap(), "-11");
    let src = "module M { export shared fn scale(x:i8)->i16 {return x+x;} } import M.scale;";
    for code in [old, src, PLUS] {
        let formatted = format_source(code).unwrap();
        assert_eq!(format_source(&formatted).unwrap(), formatted);
        check_definitions(&formatted).unwrap();
    }
    let malformed = "shared shared fn inc(x:i8)->i16 {return x+1;}";
    assert!(check_definitions(malformed).is_err());
}

#[test]
fn no_helper_may_borrow_a_shared_sibling_or_keep_a_hidden_cell() {
    let owner = r#"shared fn twice(x:i8) -> i16 {
    return x+x;
}

fn delay(x:i8) -> i16 history 1 {
    state last:i16=0;
    let out=last;
    last=twice(x);
    assert last == twice(x);
    return out;
}

fn pair(x:i8) -> [i16;2] history 1 {
    let a=step delay(x);
    let b=step delay(x);
    return [a,b];
}

entry pair every 2ms deadline 200us fallback [0;2];"#;
    let p = compile(owner).unwrap();
    assert_eq!(p.states.len(), 2);
    assert_eq!(p.instances.len(), 2);
    assert_eq!(p.reused, 2);
    assert_eq!(assertions(&p), 2);
    assert_eq!(
        p.code
            .iter()
            .filter(|op| matches!(op, Op::Next(..)))
            .count(),
        2
    );
    assert_eq!(
        evaluate(
            owner,
            &["pair(4)".into(), "pair(45)".into(), "pair(-1)".into()]
        )
        .unwrap(),
        "[0, 0]\n[8, 8]\n[90, 90]"
    );
    assert!(
        check_definitions(&owner.replace("fn delay", "shared fn delay"))
            .unwrap_err()
            .contains("cannot own state")
    );
    assert!(
        check_definitions(&owner.replace("fn pair", "shared fn pair"))
            .unwrap_err()
            .contains("step")
    );
    let alias = "fn cell(x:i8)->i8 {state old:i8=0; old=x;return old;}
        shared fn invoke(x:i8)->i8 { return cell(x); }";
    assert!(check_definitions(alias).is_err());
    let wrap = "fn cell(x:i8)->i8 {state old:i8=0; old=x;return old;}
        fn run(x:i8)->i8 {let own=step cell(x); return own;}
        shared fn invoke(x:i8)->i8 { return run(x); }";
    assert!(check_definitions(wrap).is_err());
}

#[test]
fn only_guaranteed_values_are_reused_and_obligations_stay_in_order() {
    let source = "shared fn audit(x:i8)->i16 requires {x>=0} ensures {result>=0} {
        assert x<=10;
        return x+x;
    }
    fn main(x:i8)->i16 {
        let first = audit(x);
        let last = audit(x);
        assert last < 16;
        return first;
    }
    entry main deadline 500us fallback 0;";
    let optimized = compile(source).unwrap();
    let original = source.replace("shared fn", "fn");
    let plain = compile(&original).unwrap();
    assert_eq!(assertions(&optimized), 7);
    assert_eq!(assertions(&plain), 7);
    assert!(optimized.reused > 0);
    for x in [-1, 8, 11] {
        let suite = format!("test failing {{ accept main({x}); }}");
        let a = failing_test(source, &suite).unwrap();
        let b = failing_test(&original, &suite).unwrap();
        assert_eq!(optimized.lines[a.slot], plain.lines[b.slot]);
        assert_eq!(
            assertions_up_to(&optimized, a.slot),
            assertions_up_to(&plain, b.slot)
        );
        if x == 8 {
            assert_eq!(a.slot + optimized.reused, b.slot);
        } else {
            assert_eq!(a.slot, b.slot);
        }
    }
    let too_small = source.replace(
        "fn main(x:i8)->i16",
        &format!("fn main(x:i8)->i16 budget {} ops", optimized.code.len() - 1),
    );
    assert!(check_definitions(&too_small)
        .unwrap_err()
        .contains("budget"));
    let exact = source.replace(
        "fn main(x:i8)->i16",
        &format!("fn main(x:i8)->i16 budget {} ops", optimized.code.len()),
    );
    check_definitions(&exact).unwrap();
    assert!(check_definitions(&exact.replace("shared fn", "fn"))
        .unwrap_err()
        .contains("budget"));
}

fn assertions_up_to(p: &Program, slot: usize) -> usize {
    p.code[..=slot]
        .iter()
        .filter(|op| matches!(op, Op::Assert(_)))
        .count()
}

#[test]
fn division_is_still_checked_independently_on_each_control_path() {
    let source = "shared fn divide(x:i8,y:i8)->i32? {return checked_div(x,y);}
        fn run(x:i8,y:i8)->[i32?;2] {
            return [divide(x,y),divide(x,y)];
        }
        entry run deadline 500us fallback [none(i32);2];";
    let p = compile(source).unwrap();
    assert!(p.reused > 0);
    let calls = [
        "run(21,0)".into(),
        "run(21,-2)".into(),
        "run(-128,-1)".into(),
    ];
    assert_eq!(
        evaluate(source, &calls).unwrap(),
        evaluate(&source.replace("shared fn", "fn"), &calls).unwrap()
    );
    test_program(
        source,
        "test signed {
        expect run(21,0) == [none(i32);2];
        expect run(21,-2) == [some(-10);2];
        expect run(-128,-1) == [some(128);2];
    }",
    )
    .unwrap();
    let bad = source.replace("checked_div(x,y)", "some(x/y)");
    for code in [&bad, &bad.replace("shared fn", "fn")] {
        assert!(compile(code).unwrap_err().contains("divisor may be zero"));
    }
}

#[test]
fn an_argument_is_a_value_occurrence_and_not_an_equal_spelling() {
    let text = "shared fn twice(x:i16)->i32 {return x+x;}
        fn run(x:i8) -> i32 {
            var a:i16=x;
            let p=twice(a);
            a=x+1;
            return p+twice(a);
        }
        entry run deadline 500us fallback 0;";
    assert_eq!(compile(text).unwrap().reused, 0);
    assert_eq!(evaluate(text, &["run(2)".into()]).unwrap(), "10");
}

#[test]
fn the_numbering_table_uses_the_original_call_site_and_never_renumbers_an_assertion_as_a_value() {
    let program = compile(PULSE).unwrap();
    let mapping = program.slot_map();
    assert_eq!(mapping.len(), 82);
    assert_eq!(&mapping[39..46], &[8, 9, 10, 11, 12, 39, 14]);
    let listing = program.slots();
    let rows = listing
        .lines()
        .skip(1)
        .map(|row| row.split('\t').collect::<Vec<_>>())
        .collect::<Vec<_>>();
    assert_eq!(
        &rows[39],
        &[
            "39",
            "8",
            "8",
            "3",
            "14",
            "Frames.power",
            "Binary(Mul, 0, 0)"
        ]
    );
    assert_eq!(
        &rows[8],
        &["8", "8", "8", "3", "9", "Frames.power", "Binary(Mul, 0, 0)"]
    );
    assert_eq!(
        &rows[44],
        &["44", "39", "44", "4", "14", "Frames.power", "Assert(12)"]
    );
    for (i, &j) in mapping.iter().enumerate() {
        let earlier = rows[i][2].parse::<usize>().unwrap();
        assert_eq!(rows[i][0], i.to_string());
        assert_eq!(rows[i][1], j.to_string());
        assert_eq!(mapping.iter().position(|&slot| slot == j), Some(earlier));
        if earlier != i {
            assert!(matches!(
                program.code[j],
                Op::Const(_) | Op::Not(_) | Op::Binary(..) | Op::Select(..)
            ));
        }
    }
    let plain = compile(&PULSE.replace("shared fn", "fn")).unwrap();
    assert_eq!(plain.slot_map(), (0..82).collect::<Vec<_>>());
    let windows = compile(WINDOWS).unwrap();
    assert_eq!(windows.slot_map().len(), 542);
    assert_eq!(windows.slot_map().into_iter().max(), Some(247));
}
