use clockwing_lang::{
    analyze, check_definitions, compile, evaluate, format_source, inspect, test_program, wasm,
    Profile,
};

const LINE: &str = include_str!("../projects/delay/delay.cw");
const FILTER: &str = include_str!("../programs/filter.cw");
const DELTA: &str = include_str!("../projects/trend/difference.cw");
const MOTION: &str = include_str!("../programs/motion.cw");
const HOST: &str = include_str!("../profiles/local.host");

fn fails(source: &str, expected: &str) {
    let report = check_definitions(source).unwrap_err();
    assert!(report.contains(expected), "{report}");
}

#[test]
fn the_checked_window_does_not_change_the_guest_or_the_cost() {
    let host = Profile::parse(HOST).unwrap();
    let bare = LINE.replace(" history N", "");
    for n in 1..=8 {
        let specialize = |text: &str| {
            compile(&text.replace("entry delay[3]", &format!("entry delay[{n}]"))).unwrap()
        };
        let plain = specialize(&bare);
        let bounded = specialize(LINE);
        assert_eq!(bounded.functions[0].history, Some(n));
        assert_eq!(plain.functions[0].history, None);
        assert_eq!(
            analyze(&bounded, &host).response,
            analyze(&plain, &host).response
        );
        assert_eq!(wasm(&bounded, &host).unwrap(), wasm(&plain, &host).unwrap());
    }
    let p = compile(LINE).unwrap();
    assert_eq!(analyze(&p, &host).response, 76);
    assert_eq!(p.states.len(), 3);
    assert_eq!(p.code.len(), 23);
    let at = compile(&LINE.replace("150us", "76us")).unwrap();
    at.bind(&host).unwrap();
    let late = compile(&LINE.replace("150us", "75us")).unwrap();
    assert!(late.bind(&host).is_err());
    test_program(LINE, include_str!("../projects/delay/delay.cwt")).unwrap();
}

#[test]
fn family_bounds_are_checked_separately_and_explain_the_first_failure() {
    let summary = check_definitions(LINE).unwrap();
    assert_eq!(summary.matches("structural check passed").count(), 8);
    let narrow = LINE.replace("history N", "history N - 1");
    fails(&narrow, "delay[1]");
    fails(&narrow, "first sufficient declaration is 'history 1'");
    let why = compile(&narrow).err().unwrap();
    assert!(
        why.contains("delay[3]") && why.contains("history 3"),
        "{why}"
    );
    fails(&LINE.replace("history N", "history 6"), "delay[7]");
    let displayed = inspect(LINE, false).unwrap();
    assert!(
        displayed.contains("delay[8](byte: u8) -> u8 history 8"),
        "{displayed}"
    );
    let pretty = format_source(LINE).unwrap();
    assert_eq!(format_source(&pretty).unwrap(), pretty);
    check_definitions(&pretty).unwrap();
}

#[test]
fn the_oldest_of_three_previous_values_affects_the_return() {
    let annotated = FILTER.replace(
        "fn filter(x: Sample) -> Sample",
        "fn filter(x: Sample) -> Sample history N - 1",
    );
    check_definitions(&annotated).unwrap();
    fails(
        &annotated.replace("history N - 1", "history 2"),
        "history 3",
    );
    let values = |first| {
        evaluate(
            &annotated,
            &[
                format!("filter({first})"),
                "filter(0)".into(),
                "filter(0)".into(),
                "filter(0)".into(),
            ],
        )
        .unwrap()
    };
    assert_ne!(values(0).lines().last(), values(8).lines().last());
}

#[test]
fn paired_instances_are_included_in_the_caller_window() {
    let good = MOTION
        .replace("-> Delta\n", "-> Delta history 1\n")
        .replace("-> Motion\n", "-> Motion history 1\n");
    check_definitions(&good).unwrap();
    let short = good.replace("-> Motion history 1", "-> Motion history 0");
    fails(&short, "dx.previous");
    fails(&short, "dy.previous");
    let private = good.replace("-> Delta history 1", "-> Delta history 0");
    fails(&private, "difference");
}

#[test]
fn one_live_bit_of_a_record_or_a_guard_can_keep_old_state_observable() {
    let gate = "struct Pair { fixed: u8, chosen: u8 }
        fn pick(a: u8,b: u8,c: bool) -> Pair history 1 {
            state last: bool = false;
            let chosen = if last { a } else { b };
            last = c;
            return Pair { fixed: a, chosen };
        }";
    check_definitions(gate).unwrap();
    fails(&gate.replace("history 1", "history 0"), "last");
    // Equal arms are folded before the register analysis. The runtime
    // selection disappears in this case, so a zero history is sound.
    let equal = gate
        .replace("history 1", "history 0")
        .replace("else { b }", "else { a }");
    check_definitions(&equal).unwrap();
    // Different register expressions can agree mathematically. This
    // analysis deliberately does not solve integer equivalence.
    fails(&equal.replace("else { a }", "else { min(a, a) }"), "last");
}

#[test]
fn stale_internal_state_is_allowed_when_only_the_new_value_is_returned() {
    let hidden = "fn observe(x: bool) -> bool history 0 {
        state parity: bool = false;
        parity = parity != x;
        return x;
    }";
    check_definitions(hidden).unwrap();
    let visible = hidden.replace("return x", "return parity");
    fails(&visible, "no finite bound was established");
    fails(
        &visible.replace("history 0", "history 16"),
        "no finite bound was established",
    );
    let unbounded = visible.replace(" history 0", "");
    check_definitions(&unbounded).unwrap();
}

#[test]
fn constant_expressions_and_contextual_identifiers_do_not_collide() {
    let text = "const N = 2;
        fn history(history: u8) -> u8 budget 8 ops history N - 2 { return history; }";
    check_definitions(text).unwrap();
    assert_eq!(evaluate(text, &["history(37)".into()]).unwrap(), "37");
    for bad in [
        "-1",
        "17",
        "4294967296",
        "0 history 1",
        "x",
        "0 budget 9 ops",
    ] {
        assert!(
            check_definitions(&DELTA.replace("history 1", &format!("history {bad}"))).is_err(),
            "{bad}"
        );
    }
}

#[test]
fn the_sixteenth_cell_and_its_writer_are_not_truncated() {
    let all = LINE
        .replace("1..=8", "16..=16")
        .replace("delay[3]", "delay[16]");
    check_definitions(&all).unwrap();
    fails(&all.replace("history N", "history 15"), "history 16");
}

#[test]
fn self_comparisons_and_subtraction_cannot_disclose_the_old_value() {
    for expr in [
        "previous == previous",
        "previous != previous",
        "previous <= previous",
        "previous < previous",
        "previous >= previous",
        "previous > previous",
    ] {
        let source = format!(
            "fn test_it(x:i8)->bool history 0 {{
            state previous:i8=0;
            let response={expr};
            previous=x;
            return response;
        }}"
        );
        check_definitions(&source).unwrap();
        fails(
            &source.replace(
                &format!("{} previous", expr.split_whitespace().nth(1).unwrap()),
                &format!("{} x", expr.split_whitespace().nth(1).unwrap()),
            ),
            "history 1",
        );
    }
    let source = "fn value(x:i8)->i16 history 0 {
        state prior:i8=0;
        let y=prior-prior;
        prior=x;
        return y;
    }";
    check_definitions(source).unwrap();
    for expression in [
        "prior+prior",
        "prior*prior",
        "min(prior,prior)",
        "max(prior,prior)",
        "prior-x",
    ] {
        fails(&source.replace("prior-prior", expression), "history 1");
    }
}
