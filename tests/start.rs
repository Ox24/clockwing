//! Exercise the public CLI from a directory without a repository or toolchain.
use std::fs;
use std::path::Path;
use std::process::Command;

fn run(cwd: &Path, args: &[&str], success: bool) -> String {
    let output = Command::new(env!("CARGO_BIN_EXE_clockwing"))
        .current_dir(cwd)
        .args(args)
        .output()
        .unwrap();
    assert_eq!(output.status.success(), success, "{args:?} {output:?}");
    let (result, noise) = if success {
        (output.stdout, output.stderr)
    } else {
        (output.stderr, output.stdout)
    };
    assert!(noise.is_empty(), "{args:?} {noise:?}");
    String::from_utf8(result).unwrap()
}

#[test]
fn start_from_source_then_check_the_timing_and_weaken_the_specification() {
    let parent = std::env::temp_dir().join(format!("clockwing-new-{}", std::process::id()));
    fs::create_dir(&parent).unwrap();
    let name = "my new project";
    let project = parent.join(name);
    let path = |file: &str| project.join(file);
    for args in [
        vec!["new"],
        vec!["new", "."],
        vec!["new", "--bad"],
        vec!["new", name, "extra"],
        vec!["new", "missing/child"],
    ] {
        run(&parent, &args, false);
    }
    assert_eq!(fs::read_dir(&parent).unwrap().count(), 0);
    assert!(run(&parent, &["new", name], true).contains("clockwing test main.cw main.cwt"));
    let template = Path::new(env!("CARGO_MANIFEST_DIR")).join("projects/start");
    let files = fs::read_dir(&template)
        .unwrap()
        .map(|x| x.unwrap().file_name().to_str().unwrap().to_string())
        .collect::<Vec<_>>();
    assert_eq!(fs::read_dir(&project).unwrap().count(), files.len());
    for file in &files {
        assert_eq!(
            fs::read(path(file)).unwrap(),
            fs::read(template.join(file)).unwrap(),
            "{file}"
        );
    }
    let ok = |args: &[&str]| run(&project, args, true);
    for f in ["main.cw", "entry.cw", "main.cwt"] {
        ok(&["fmt", f, "--check"]);
    }
    ok(&["check", "main.cw"]);
    let call = "distance(-5, 3)";
    assert_eq!(ok(&["eval", "main.cw", call]).trim(), "8");
    assert!(ok(&["trace", "main.cw", call]).contains("return"));
    assert!(ok(&["inspect", "app.cwp"]).contains("20 operations"));
    let timing = ["check", "app.cwp", "example.host"];
    assert!(ok(&timing).contains("70 us / 100 us"));
    let script = ok(&["simulate", "app.cwp", "example.host", "calls.cwr"]);
    assert_eq!(
        script
            .trim()
            .lines()
            .map(|x| x.rsplit(" · ").next().unwrap())
            .collect::<Vec<_>>(),
        ["8", "8", "0", "65535"]
    );
    let entry = fs::read_to_string(path("entry.cw")).unwrap();
    fs::write(path("entry.cw"), entry.replace("100us", "70us")).unwrap();
    assert!(ok(&timing).contains("70 us / 70 us"));
    fs::write(path("entry.cw"), entry.replace("100us", "69us")).unwrap();
    assert!(run(&project, &timing, false).contains("70 us / 69 us"));
    let suite = ["test", "main.cw", "main.cwt"];
    let question = ["contract", "main.cw", "--call", call, "--candidate", "9"];
    assert!(ok(&suite).contains("5 checks"));
    assert!(ok(&question).contains("Excluded at line 5"));
    let original = fs::read_to_string(path("main.cw")).unwrap();
    let weak = original
        .lines()
        .filter(|x| !x.contains("||"))
        .collect::<Vec<_>>()
        .join("\n");
    fs::write(path("main.cw"), &weak).unwrap();
    assert!(ok(&suite).contains("5 checks"));
    let answer = ok(&question);
    assert!(answer.contains("permitted"), "{answer}");

    // An edited project, an existing file and even an empty directory
    // are never used as destinations.
    assert!(run(&parent, &["new", name], false).contains("already exists"));
    run(&project, &["new", "main.cw"], false);
    assert_eq!(fs::read_to_string(path("main.cw")).unwrap(), weak);
    for file in &files {
        fs::remove_file(path(file)).unwrap();
    }
    run(&parent, &["new", name], false);
    fs::remove_dir(project).unwrap();
    fs::remove_dir(parent).unwrap();
}
