use clockwing_lang::{
    compile,
    contract::{
        analyze, explore,
        Scope::{self, *},
    },
    Check,
};

const WEAK: &str = include_str!("../examples/thermal.cw");
const FULL: &str = include_str!("../paper/examples/complete.cw");
const START: &str = "task Spec period 5000 deadline 1000 fresh 1500
input request : bool at 0
state old : bool = false
output signal : bool at 0 fallback false
";
const BODY: &str = "next old = request\nwrite signal = request\n";
const OUTPUT: &str = "ensures result(signal) == request\n";
const STATE: &str = "ensures result(old) == request\n";

fn inspect(source: &str, scope: Scope) -> Check<String> {
    explore(&compile(source)?, scope, 100_000)
}

#[test]
fn same_controller_different_contracts() {
    let gap = inspect(WEAK, Outputs).unwrap();
    assert!(gap.contains("temp = 0, old on = 0"));
    assert!(gap.contains("Program · next on = 0, fan = 0"));
    assert!(gap.contains("Also permitted · next on = 0, fan = 1"));
    assert!(gap.contains("fan on line 8"));
    for scope in [Outputs, Transition] {
        let full = inspect(FULL, scope).unwrap();
        assert!(
            full.contains("332 admitted contexts · 332 permitted assignments · 1328 evaluations")
        );
    }
    let p = compile(FULL).unwrap();
    assert!(explore(&p, Transition, 1327)
        .unwrap_err()
        .starts_with("INCONCLUSIVE"));
    assert!(explore(&p, Transition, 1328).is_ok());
}

#[test]
fn determine_outputs_independently_of_memory() {
    let code = format!("{START}{BODY}{OUTPUT}");
    let out = inspect(&code, Outputs).unwrap();
    assert!(out.contains("4 admitted contexts · 8 permitted assignments"));
    let state = inspect(&code, Transition).unwrap();
    assert!(state.contains("Different · next old"));
    let full = code + STATE;
    assert!(inspect(&full, Transition)
        .unwrap()
        .contains("4 permitted assignments"));
}

#[test]
fn relations_must_free_all_writers_together() {
    let code = format!("{START}{BODY}ensures result(signal) == result(old)\n");
    let pair = inspect(&code, Outputs).unwrap();
    assert!(pair.contains("Also permitted · next old = 1, signal = 1"));
}

#[test]
fn distinguish_domain_errors_and_broken_conformance() {
    for req in ["false", "old"] {
        let code = format!("{START}requires {req}\n{BODY}");
        assert!(inspect(&code, Outputs)
            .unwrap_err()
            .contains("initialization"));
    }
    let code = format!("{START}requires request\n{BODY}ensures result(signal)\n");
    assert!(inspect(&code, Outputs)
        .unwrap()
        .contains("2 admitted contexts"));
    let failure = code.replace("result(signal)", "!result(signal)");
    assert!(inspect(&failure, Outputs)
        .unwrap_err()
        .contains("violates its own contract"));
    let failed_assert = format!("{START}assert !request\n{BODY}{OUTPUT}");
    assert!(inspect(&failed_assert, Outputs)
        .unwrap_err()
        .contains("request = 1"));
}

#[test]
fn ambiguity_may_be_outside_reachable_states() {
    let code=format!("{START}next old = false\nwrite signal = request\nensures old || result(signal) == request\n");
    let msg = inspect(&code, Outputs).unwrap();
    assert!(msg.contains("old old = 1"));
    assert!(msg.contains("Reachability is unknown"));
}

#[test]
fn replay_word_boundaries_and_negative_quotients() {
    let code = "task Bound period 5000 deadline 1000 fresh 1000
input x : int[-3,3] at 0
output half : int[-1,1] at 0 fallback 0
output ceiling : int[2147483646,2147483647] at 4 fallback 2147483647
output floor : int[-2147483648,-2147483647] at 8 fallback -2147483648
write half = x / 2
write ceiling = 2147483647
write floor = -2147483648
ensures result(half) == x / 2
ensures result(ceiling) == 2147483647
ensures result(floor) == -2147483648";
    assert!(inspect(code, Outputs)
        .unwrap()
        .contains("7 permitted assignments · 84 evaluations"));
}

#[test]
fn nested_preconditions_are_caller_obligations() {
    let code = include_str!("../blocks/merge.cw");
    assert!(inspect(code, Outputs).unwrap().contains("Also permitted"));
    let bad = code.replace("east = east && clear", "east = east");
    // Make the outputs unambiguous so enumeration reaches the bad caller.
    let bad=bad.to_string()+"\nensures result(westGate) == line.sendWest\nensures result(eastGate) == line.sendEast\n";
    assert!(inspect(&bad, Outputs).unwrap_err().contains("line 7"));
}

#[test]
fn solver_uncertainty_or_inconsistent_model_never_passes() {
    let p = compile(WEAK).unwrap();
    for answer in ["unknown", "timeout", "", "sat\nunknown", "unsat\nunsat"] {
        assert!(analyze(&p, Outputs, |_| Ok(answer.to_owned())).is_err());
    }
    let mut replies = ["sat\nunsat", "sat", "sat ((v0 0) (v1 1) (w8 0) (w9 0))"].into_iter();
    assert!(analyze(&p, Outputs, |_| Ok(replies.next().unwrap().into()))
        .unwrap_err()
        .contains("failed concrete replay"));
}

#[test]
fn all_boolean_specifications_against_a_table_oracle() {
    // For four input-state pairs, constrain any subset of the four
    // implementation results. A missing row allows either output value.
    for mask in 0u8..16 {
        let mut code = format!("{START}{BODY}");
        for row in 0..4 {
            if mask & (1 << row) == 0 {
                continue;
            }
            let x = row & 1 != 0;
            let y = row & 2 != 0;
            code.push_str(&format!(
                "ensures request != {x} || old != {y} || result(signal) == {x}\n"
            ));
        }
        assert_eq!(
            inspect(&code, Outputs)
                .unwrap()
                .starts_with("The contract determines"),
            mask == 15
        );
        assert!(inspect(&code, Transition)
            .unwrap()
            .contains("Also permitted"));
    }
}

#[test]
fn show_the_real_alternatives_and_exclusion_lines() {
    use clockwing_lang::contract::cases;
    let weak = compile(WEAK).unwrap();
    let full = compile(FULL).unwrap();
    let gap = cases(&weak, "60,0").unwrap();
    assert_eq!(
        gap,
        "status\tfan\tnext on\nprogram\t0\t0\npermitted\t1\t0\npermitted\t0\t1\npermitted\t1\t1\n"
    );
    let table = cases(&full, "60,1").unwrap();
    assert!(table.contains("program\t1\t1"));
    assert_eq!(table.matches("excluded at line").count(), 3);
    assert!(cases(&weak, "-41,0").unwrap_err().contains("temp"));
    assert!(cases(&weak, "60").unwrap_err().contains("old on"));
    assert!(cases(&weak, "125,1,1").is_err());
    let req = compile(&format!("{START}requires request\n{BODY}")).unwrap();
    assert!(cases(&req, "0,1").unwrap_err().contains("precondition"));
    let large = compile(include_str!("../examples/limit.cw")).unwrap();
    assert!(cases(&large, "10,-4,20").unwrap().contains("program\t10"));
    let too_large=compile("task Copy period 200 deadline 100 fresh 100\ninput a : int[-3,3] at 0\noutput command : int[-5000,5000] at 0 fallback 0\nwrite command = a").unwrap();
    assert!(cases(&too_large, "2").unwrap_err().contains("4,096"));
}

#[test]
fn nested_absent_tags_hide_payloads_only_in_source_equality() {
    // All four writer slots can vary in the packed view. The language
    // sees none, some(none), some(some(none)) and the two Boolean cases.
    let src = "fn identity(x: bool???) -> bool???
        ensures { result == x }
        { return x; }
        entry identity deadline 1ms fallback none(bool??);";
    for view in [Outputs, Transition] {
        let r = inspect(src, view).unwrap();
        // Five equivalence classes have sizes 8, 4, 2, 1, 1.
        assert!(
            r.contains("16 admitted contexts · 86 permitted assignments · 256 evaluations"),
            "{r}"
        );
    }
    for view in [PackedOutputs, PackedTransition] {
        let r = inspect(src, view).unwrap();
        assert!(r.contains("allows different packed"), "{r}");
        assert!(r.contains("result.payload"), "{r}");
    }
    let raw = compile(src).unwrap();
    let a = clockwing_lang::contract::query(&raw, Outputs);
    let b = clockwing_lang::contract::query(&raw, PackedOutputs);
    assert_ne!(a, b);
    // Removing the clause permits different **source** values, too.
    let weak = src.replace("ensures { result == x }", "");
    assert!(inspect(&weak, Outputs)
        .unwrap()
        .contains("Different · result.present"));
}

#[test]
fn presence_is_local_to_the_correct_component_and_instance() {
    let source = "struct Pair { left: bool?, right: bool? }
        fn both(x: Pair) -> Pair
            ensures { result == x }
            { return x; }
        entry both deadline 2ms fallback Pair { left: none(bool), right: none(bool) };";
    let r = inspect(source, Outputs).unwrap();
    assert!(
        r.contains("16 admitted contexts · 36 permitted assignments · 256 evaluations"),
        "{r}"
    );
    let weak = source.replace("result == x", "result.left == x.left");
    let r = inspect(&weak, Outputs).unwrap();
    assert!(r.contains("Different · result.right.present"), "{r}");

    let source = "fn store(x: bool?) -> bool
            ensures { result }
            ensures { after(saved) == x }
            { state saved: bool? = none(bool); saved = x; return true; }
        fn main(x: bool?) -> bool
            ensures { result }
            { let ok = step store(x); return ok; }
        entry main deadline 1ms fallback false;";
    for scope in [Outputs, Transition, PackedOutputs] {
        assert!(inspect(source, scope).unwrap().contains("determines"));
    }
    let r = inspect(source, PackedTransition).unwrap();
    assert!(
        r.contains("Different · next") && r.contains("saved.payload"),
        "{r}"
    );
    let loose = source.replace("ensures { after(saved) == x }", "");
    assert!(inspect(&loose, Transition)
        .unwrap()
        .contains("saved.present"));
}

#[test]
fn no_false_masking_of_zero_or_similarly_named_record_fields() {
    let present = "fn unrestricted() -> int[0..=0]? { return none(int[0..=0]); }
        entry unrestricted deadline 1ms fallback none(int[0..=0]);";
    let r = inspect(present, Outputs).unwrap();
    assert!(r.contains("Different · result.present"), "{r}");
    let named = "struct S { present: bool, payload: bool }
        fn nominal() -> S ensures { !result.present }
            { return S { present:false, payload:false }; }
        entry nominal deadline 1ms fallback S { present:false, payload:false };";
    let r = inspect(named, Outputs).unwrap();
    assert!(r.contains("Different · result.payload"), "{r}");
}
