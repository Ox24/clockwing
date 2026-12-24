//! CLI diagnostics are part of the editing workflow. In particular a
//! line inside an argument, a test, a manifest and a linked unit have
//! distinct coordinate systems.
use clockwing_lang::{check_definitions, project::position};
use std::fs;
use std::path::Path;
use std::process::Command;

fn error(work: &Path, args: &[&str]) -> String {
    let report = Command::new(env!("CARGO_BIN_EXE_clockwing"))
        .current_dir(work)
        .args(args)
        .output()
        .unwrap();
    assert_eq!(report.status.code(), Some(1), "{args:?} {report:?}");
    assert!(report.stdout.is_empty());
    let msg = String::from_utf8(report.stderr).unwrap();
    assert!(!msg.contains('\x1b') && !msg.contains('\u{202e}'));
    msg
}

#[test]
fn operator_errors_and_specific_repairs() {
    for (source,row,col,reason) in [
        ("fn scale(x:i16, by:i16) -> i32 {\n    return x\n        / by;\n}",3,9,"checked_div"),
        ("fn at(xs:[u8;4], i:u8) -> u8 {\n    return xs[i];\n}",2,14,"get(array, index)"),
        ("fn pair(x:u8) -> [u8;2] {\n    return [x, 500];\n}",2,12,"element [1]"),
        ("fn same(x:Widget)->i8{return 0;}",1,11,"unknown type 'Widget'"),
        ("fn f()->[i8;2]{return [1,2,3];}",1,23,"expected 2, found 3"),
        ("enum Mode { Idle, Ready, Fault, Off }\nfn active(s: Mode) -> bool {\n    return match s {\n        Mode.Idle => false,\n        Mode.Ready => true,\n    };\n}",3,12,"missing Mode.Fault, Mode.Off"),
        ("fn ok(x:i8)->i8 {\n    return (\n       bad\n    );\n}",3,8,"unknown value"),
        ("fn ok(x:i8)->i8 {\n    return x;\n",2,14,"expected"),
        ("fn ok(x:i8)->i8 {\n    state n: u8 = -1;\n    return x;\n}",2,19,"initial value"),
    ] {
        let why=check_definitions(source).unwrap_err();
        assert_eq!(position(&why),Some((row,Some(col))),"{why}\n{source}");
        assert!(why.contains(reason),"{why}\n{source}");
    }
    for name in ["line", "proposed", "call", "test"] {
        let msg =
            check_definitions(&format!("fn {name}()->i8 {{\n return missing;\n}}")).unwrap_err();
        assert_eq!(position(&msg), Some((2, Some(9))), "{msg}");
    }
    for msg in [
        "deadline 10",
        "costs fit\nsee line 9",
        "line 0",
        "call 1 — line 1 column 2",
        "proposed return value — line 1",
        "line 18446744073709551616",
    ] {
        assert_eq!(position(msg), None, "{msg}");
    }
}

#[test]
fn errors_use_the_original_buffer_and_file() {
    let dir = std::env::temp_dir().join(format!("clockwing-errors-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let write = |name: &str, text: &str| fs::write(dir.join(name), text).unwrap();
    let rejected = |args: &[&str]| error(&dir, args);
    write("types.cw", "// Ω\r\nstruct Point { x:i8 }\r\n");
    write(
        "math.cw",
        "fn twice(x:i16) -> i32 {\r\n\treturn x + wrong; // \x1b[34mΔ\u{202e}\r\n}\r\n",
    );
    write("bad.cwp", "# a manifest\nsource types.cw\nsource math.cw\n");
    for args in [
        ["check", "bad.cwp"],
        ["check", "math.cw"],
        ["verify", "math.cw"],
    ] {
        let msg = rejected(&args);
        assert!(
            msg.starts_with("math.cw:2:13: error: twice · unknown value 'wrong'"),
            "{msg}"
        );
        assert!(msg.contains("2 |     return x + wrong;"));
        assert!(msg.contains("  |                ^~~~~"));
        assert!(!msg.contains("line 5"));
    }
    write("case.cwt", "test signed {\n    expect twice(-7) == 0;\n}");
    write("math.cw", "fn test() -> i32 {\n    return unknown;\n}");
    assert!(rejected(&["test", "math.cw", "case.cwt"]).starts_with("math.cw:2:12:"));
    write(
        "math.cw",
        "fn twice(x:i16) -> i32 {return x*2;}\nentry twice deadline 1ms fallback 0;",
    );
    let miss = rejected(&["test", "bad.cwp", "case.cwt"]);
    assert!(
        miss.starts_with("case.cwt:2:5: error: test signed · twice — expected 0, got -14"),
        "{miss}"
    );
    write("case.cwt", "test signed {\n    expect twice(-7) == 0\n}");
    assert!(rejected(&["test", "math.cw", "case.cwt"]).starts_with("case.cwt:3:1:"));
    write("sample.host", include_str!("../profiles/local.host"));
    write("broken.host", "# unexpected field\nbroken 1\n");
    write("run.cwr", "twice(1)\n\nmiss(2)");
    assert!(rejected(&["check", "math.cw", "broken.host"]).starts_with("broken.host:2:1:"));
    assert!(
        rejected(&["simulate", "math.cw", "sample.host", "run.cwr"]).starts_with("run.cwr:3:1:")
    );
    write("bad.cwp", "source types.cw\nsource ../bad.cw");
    assert!(rejected(&["check", "bad.cwp"]).starts_with("bad.cwp:2:1:"));
    for mode in ["eval", "trace"] {
        let msg = rejected(&[mode, "math.cw", "twice(2)", "twice() unexpected"]);
        assert!(msg.starts_with("call 2 — "), "{msg}");
        assert!(!msg.contains("math.cw:"));
    }
    let long = format!(
        "fn f()->i8 {{ return {}miss; }} //{}",
        " ".repeat(31000),
        "x".repeat(30000)
    );
    write("math.cw", &long);
    let msg = rejected(&["check", "math.cw"]);
    assert!(
        msg.contains("...") && msg.contains("miss;") && msg.contains("^~~~") && msg.len() < 320
    );
    for f in [
        "types.cw",
        "math.cw",
        "bad.cwp",
        "case.cwt",
        "sample.host",
        "broken.host",
        "run.cwr",
    ] {
        fs::remove_file(dir.join(f)).unwrap();
    }
    fs::remove_dir(&dir).unwrap();
}
