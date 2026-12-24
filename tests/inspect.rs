use clockwing_lang::{compile, evaluate, inspect, project::Project, Profile};
use std::process::Command;

#[test]
fn metadata_lists_all_members_and_one_concrete_entry() {
    let source = include_str!("../programs/center.cw");
    let listing = inspect(source, true).unwrap();
    let lines: Vec<Vec<_>> = listing
        .lines()
        .map(|line| line.split('\t').collect())
        .collect();
    assert_eq!(lines.len(), 8);
    assert_eq!(lines.iter().filter(|row| !row[9].is_empty()).count(), 1);
    let p = compile(source).unwrap();
    let h = Profile::parse(include_str!("../profiles/local.host")).unwrap();
    p.bind(&h).unwrap();
    for (i, row) in lines.into_iter().enumerate() {
        let n = i % 4 + 1;
        let name = if i < 4 { "mean" } else { "center" };
        assert_eq!(row.len(), 11);
        assert!(source
            .lines()
            .nth(row[0].parse::<usize>().unwrap() - 1)
            .unwrap()
            .starts_with(&format!("fn {name}[")));
        assert_eq!(row[1], format!("{name}[{n}]"));
        assert!(row[2].starts_with(&format!("{name}[{n}](xs: [i16; {n}]) -> ")));
        assert_eq!(row[5], (n * 4).to_string());
        assert_eq!(row[6], (if i < 4 { 4 } else { n * 4 }).to_string());
        assert_eq!(row[8], if i < 4 { "1" } else { "2" });
        assert_eq!(row[10], format!("{name}[{n}]([0; {n}])"));
        assert!(evaluate(source, &[row[10].into()]).is_ok());
        if !row[9].is_empty() {
            assert_eq!(row[1], p.name);
            assert_eq!(row[3], p.code.len().to_string());
            assert_eq!(row[4], p.states.len().to_string());
            assert_eq!(row[9], "every 1000us · deadline 200us · freshness 200us");
        }
    }
}

#[test]
fn templates_are_type_checked_literals_not_assumed_feasible_calls() {
    let source="enum Mode{In,Out}
        struct Item { mode:Mode, flags:[bool;2], low:int[5..=9], high:int[-9..=-2], code:i8?, data:[i16?;2]? }
        fn pick(a:Item)->Mode requires {a.mode==Mode.Out} {return a.mode;}
        fn zero()->i32{return 0;}";
    let rows = inspect(source, true).unwrap();
    let call = rows.lines().next().unwrap().rsplit('\t').next().unwrap();
    assert_eq!(call,"pick(Item { mode: Mode.In, flags: [false; 2], low: 5, high: -2, code: none(i8), data: none([i16?; 2]) })");
    assert!(evaluate(source, &[call.into()])
        .unwrap_err()
        .contains("Precondition"));
    assert_eq!(
        evaluate(source, &[call.replace("Mode.In", "Mode.Out")]).unwrap(),
        "Mode.Out"
    );
    assert!(rows.ends_with("\tzero()"));
    let prose = inspect(source, false).unwrap();
    assert!(!prose.contains("Entry ·"));
    assert!(prose.contains("fail preconditions"));
}

#[test]
fn linked_rows_stay_canonical_but_the_terminal_follows_the_original_units() {
    let before = "// first\nfn a()->u8{return 0;}\n";
    let after="// second\nfn b[N in 1..=2]()->u8{return a()+N;}\nentry b[2] sporadic 5ms deadline 900us fallback 0;";
    let project = Project::load("source a.cw\nsource b.cw".into(), |path| {
        Ok(if path == "a.cw" { before } else { after }.into())
    })
    .unwrap();
    let rows = project.inspect(true).unwrap();
    assert_eq!(rows, inspect(project.source(), true).unwrap());
    assert_eq!(
        rows.lines()
            .filter(|line| line.starts_with("5\tb["))
            .count(),
        2
    );
    let terminal = project.inspect(false).unwrap();
    assert!(terminal.contains("a.cw:2"));
    assert_eq!(terminal.matches("b.cw:2").count(), 2);
    assert!(terminal.contains("sporadic 5000us · deadline 900us"));
    let isolated = inspect(
        &after.replace("a()+", "").replace("sporadic 5ms ", ""),
        false,
    )
    .unwrap();
    assert!(isolated.contains("isolated call · deadline 900us"));
}

#[test]
fn cli_exposes_the_same_rows_and_fails_closed_on_invalid_code() {
    let cli = env!("CARGO_BIN_EXE_clockwing");
    let output = Command::new(cli)
        .args(["inspect", "programs/motion.cw", "--rows"])
        .output()
        .unwrap();
    assert!(output.status.success());
    let rows = String::from_utf8(output.stdout)
        .unwrap()
        .replace("\r\n", "\n");
    assert_eq!(
        rows.trim_end(),
        inspect(include_str!("../programs/motion.cw"), true).unwrap()
    );
    assert!(rows.contains("\t2\t8\t8\t0\t1\t"));
    let err = Command::new(cli)
        .args(["inspect", "programs/motion.cw", "--bogus"])
        .output()
        .unwrap();
    assert!(!err.status.success());
    assert!(inspect("fn bad(x:u8)->i8{return x;}", true).is_err());
}
