use clockwing_lang::{check_definitions, compile, format_source, test_program, wasm, Profile};
use std::fs;
use std::path::Path;
use std::process::Command;

fn stable(source: &str) -> String {
    let formatted = format_source(source).unwrap_or_else(|why| panic!("{why}\n{source}"));
    assert_eq!(format_source(&formatted).unwrap(), formatted, "{source}");
    assert!(!formatted.contains('\r'));
    assert!(formatted.is_empty() || formatted.ends_with('\n'));
    for line in formatted.lines() {
        assert!(!line.ends_with([' ', '\t']), "{line}");
    }
    formatted
}

#[test]
fn compact_source_and_suite_have_one_stable_layout() {
    let source = "fn maximum(xs :[ i16 ;4 ]) ->i16 ensures{all x in xs{x<= result}} ensures{any x in xs{x==result}}{var best=xs[0];for x in xs{if x>best{best=x;}}return best;}entry maximum deadline 120 us fallback 0;";
    let formatted = stable(source);
    assert_eq!(formatted, include_str!("../programs/maximum.cw"));
    let tests = stable("test all_negative{expect maximum([-8,-3,-5,-2])==-2;}");
    assert_eq!(
        tests,
        "test all_negative {\n    expect maximum([-8, -3, -5, -2]) == -2;\n}\n"
    );
    test_program(&formatted, &tests).unwrap();
    let shift = stable("const D=2;fn sign(x:int[-3..=4])->i8{return -x- -3;}entry sign every D ms deadline 1 ms fallback -1;");
    assert!(shift.contains("return -x - -3;"));
    assert!(shift.contains("entry sign every D ms deadline 1ms fallback -1;"));
    check_definitions(&shift).unwrap();
}

#[test]
fn comments_survive_in_place_even_inside_expressions() {
    let source="// Header Δ\r\n fn f(// Parameters\r\nx:i16 // samples  \r\n)->i32{\r\n// Start\r\nlet y=x+ // add a bias\r\n 3; // Done\r\n return y;\r\n}// Footer";
    let out = stable(source);
    let comments = out
        .lines()
        .filter_map(|s| s.split_once("//").map(|(_, m)| m))
        .collect::<Vec<_>>();
    assert_eq!(
        comments,
        [
            " Header Δ",
            " Parameters",
            " samples",
            " Start",
            " add a bias",
            " Done",
            " Footer"
        ]
    );
    assert!(out.contains("x: i16 // samples\n"));
    assert!(out.contains("x + // add a bias\n"));
    assert!(out.ends_with("} // Footer\n"));
    check_definitions(&out).unwrap();
    assert_eq!(stable("  // Read only  \t\r\n"), "// Read only\n");
    assert_eq!(stable(""), "");
}

#[test]
fn whitespace_changes_cannot_join_distinct_tokens_or_split_operators() {
    let raw="type Word=int[-30..=30]; fn adjust(a: Word,b:Word) -> i32 {var n=- -a; n+=b;n-= -b;n*= -2;n/= -1;n%=7;if !(n==3)&&b!=4 || b<= -7 {return -n;}return n;}";
    let first = stable(raw);
    assert!(first.contains("n -= -b;"));
    assert!(first.contains("if !(n == 3) && b != 4 || b <= -7"));
    check_definitions(&first).unwrap();
    assert_eq!(stable(&first.replace(' ', "\t  \n")), first);
    assert!(format_source("fn keep()->i32{return 1 / / 2;}").is_ok());
    assert!(format_source("fn f()->i32{return 1 . . 2;}").is_err());
    let nested = stable("type Tag=bool??;fn keep(a:[Tag;2])->[Tag;2]{return [a[0], a[1]];}");
    assert!(nested.contains("type Tag = bool??;"));
    assert!(nested.contains("return [a[0], a[1]];"));
    check_definitions(&nested).unwrap();
}

#[test]
fn every_shipped_program_preserves_tests_and_the_executable() {
    let host = Profile::parse(include_str!("../profiles/local.host")).unwrap();
    let mut guests = 0;
    for file in fs::read_dir("programs")
        .unwrap()
        .map(|f| f.unwrap().path())
        .filter(|f| f.extension().is_some_and(|x| x == "cw"))
    {
        let old = fs::read_to_string(&file).unwrap();
        let tests = fs::read_to_string(file.with_extension("cwt")).unwrap();
        let new = stable(&old);
        let suite = stable(&tests);
        assert_eq!(new, old, "{}", file.display());
        assert_eq!(suite, tests, "{}", file.with_extension("cwt").display());
        assert_eq!(
            test_program(&old, &tests).unwrap(),
            test_program(&new, &suite).unwrap()
        );
        check_definitions(&new).unwrap();
        if old.contains("\nentry ") {
            let code = |src: &str| wasm(&compile(src).unwrap(), &host).unwrap();
            assert_eq!(code(&old), code(&new), "{}", file.display());
            guests += 1;
        }
    }
    assert!(guests >= 13);
    let root = Path::new("projects/mailbox");
    let file = |name: &str| fs::read_to_string(root.join(name)).unwrap();
    let project =
        clockwing_lang::project::Project::load(file("arrival.cwp"), |s| Ok(stable(&file(s))))
            .unwrap();
    test_program(project.source(), &stable(&file("cases.cwt"))).unwrap();
    let original =
        clockwing_lang::project::Project::load(file("arrival.cwp"), |s| Ok(file(s))).unwrap();
    let code = |s: &str| wasm(&compile(s).unwrap(), &host).unwrap();
    assert_eq!(project.source(), original.source());
    assert_eq!(stable(&file("cases.cwt")), file("cases.cwt"));
    assert_eq!(code(project.source()), code(original.source()));
}

#[test]
fn guarded_limits_and_unbalanced_input_are_errors() {
    for s in [
        "fn f(){return 2;",
        "test t {expect x(] == 3;}",
        "type Ab = i16;}",
        "task A",
        "source x.cw",
        "fn f(){}//\0",
    ] {
        assert!(format_source(s).is_err(), "{s:?}");
    }
    assert!(format_source(&format!("fn f{}{}", "(".repeat(110), ")".repeat(110))).is_err());
    let wide = format!("fn f()->u8{{{}return 1;}}", "a=1;".repeat(7600));
    assert!(format_source(&wide).is_err());
    let tall = format!("fn f()->u8{{{}return 1;}}", "//\n".repeat(12000));
    assert!(format_source(&tall)
        .unwrap_err()
        .contains("formatted source exceeds"));
}

#[test]
fn cli_preview_check_and_new_file_leave_the_input_untouched() {
    let cli = env!("CARGO_BIN_EXE_clockwing");
    let dir = std::env::temp_dir().join(format!("clockwing-fmt-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let file = dir.join("input.cw");
    let target = dir.join("out.cw");
    let source = "fn square(x:i8)->i32{return x*x;}";
    fs::write(&file, source).unwrap();
    let check = |p: &Path| {
        Command::new(cli)
            .arg("fmt")
            .arg(p)
            .arg("--check")
            .output()
            .unwrap()
    };
    let write = || {
        Command::new(cli)
            .arg("fmt")
            .arg(&file)
            .arg("--out")
            .arg(&target)
            .output()
            .unwrap()
    };
    assert!(!check(&file).status.success());
    assert!(write().status.success());
    assert!(check(&target).status.success());
    let preview = Command::new(cli).arg("fmt").arg(&file).output().unwrap();
    assert_eq!(preview.stdout, fs::read(&target).unwrap());
    assert_eq!(preview.stdout, stable(source).as_bytes());
    assert!(!write().status.success());
    assert_eq!(fs::read_to_string(&file).unwrap(), source);
    fs::remove_file(&file).unwrap();
    fs::remove_file(&target).unwrap();
    fs::remove_dir(&dir).unwrap();
}
