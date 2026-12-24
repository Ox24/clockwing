use clockwing_lang::*;
const HEAD: &str = "cycle,wake_ns,prepare_ns,finish_ns,status\n";
#[test]
fn observed_phase_budgets_are_independent() {
    let p = compile(include_str!("../examples/diverter.cw")).unwrap();
    let h = Profile::parse(include_str!("../profiles/pac.host")).unwrap();
    let check = |row: &str| audit(&p, &h, &format!("{HEAD}{row}"));
    assert!(check("1,20000,44000,10000,Ok").is_ok());
    for (row, k) in [
        ("1,20001,44000,10000,Ok", "snapshot jitter"),
        ("1,20000,44001,10000,Ok", "preparation"),
        ("1,0,0,10001,Ok", "handoff"),
    ] {
        let text = check(row).unwrap_err();
        assert!(text.contains("PROFILE CONTRADICTED"));
        assert!(text
            .lines()
            .any(|l| l.starts_with(k) && l.ends_with("first cycle 1")));
    }
    for bad in [
        "",
        "1,a,2,3,Ok",
        "1,0,0,1,Ok,",
        "1,0,1,18446744073709551615,Ok",
    ] {
        assert!(check(bad).is_err());
    }
}

#[test]
fn recorded_runs_falsify_the_synthetic_profile() {
    let p = compile(include_str!("../examples/diverter.cw")).unwrap();
    let h = Profile::parse(include_str!("../profiles/pac.host")).unwrap();
    for n in 1..=3 {
        let csv = std::fs::read_to_string(format!("research/results/desktop/run{n}.csv")).unwrap();
        assert!(audit(&p, &h, &csv)
            .unwrap_err()
            .starts_with("PROFILE CONTRADICTED"));
    }
}
