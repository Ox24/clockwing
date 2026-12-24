use clockwing_lang::{evaluate, project::Project, test_program, trace_calls};

fn calls(names: &[&str]) -> Vec<String> {
    names.iter().map(|x| x.to_string()).collect()
}

fn run(source: &str, names: &[&str]) -> String {
    trace_calls(source, &calls(names), true).unwrap()
}

fn transfers(trace: &str) -> Vec<(&str, &str)> {
    trace
        .lines()
        .filter_map(|row| {
            let fields = row.split('\t').collect::<Vec<_>>();
            assert_eq!(fields.len(), 4);
            fields[0].parse::<usize>().unwrap();
            fields[1].parse::<usize>().unwrap();
            matches!(fields[2], "reset" | "commit").then_some((fields[2], fields[3]))
        })
        .collect()
}

#[test]
fn nested_loops_only_trace_the_selected_iterations_and_leave_early() {
    let source = "fn walk(xs: [u8; 3]) -> i32 {
        var count = 0;
        var pos = 0;
        while pos < 3 limit 3 {
            let item = xs[pos];
            pos += 1;
            for k in 0..2 {
                if item == 0 { break; }
                if item == 1 { continue; }
                if item == 2 { return count; }
                count += 1;
            }
        }
        return count;
    }";
    let t = run(source, &["walk([0,1,2])", "walk([3,3,3])"]);
    assert_eq!(t.matches("\tbreak\t").count(), 1);
    assert_eq!(t.matches("\tcontinue\t").count(), 2);
    assert_eq!(t.matches("\twhile\tfalse").count(), 1);
    assert_eq!(
        transfers(&t),
        [("commit", "walk = 0"), ("commit", "walk = 6")]
    );
    let search = run(
        include_str!("../programs/search.cw"),
        &["find([1,4,0,4],4)"],
    );
    assert!(search.contains("14\t1\treturn\tsome(1)"));
    assert!(!search.contains("i = 2"));
    assert_eq!(search.matches("\treduce\t").count(), 1);
}

#[test]
fn failed_calls_reset_only_the_owner_and_its_staged_children() {
    let source = include_str!("../programs/motion.cw").replace(
        "return Motion { dx, dy };",
        "assert p.y != 7; return Motion { dx, dy };",
    );
    let t = run(
        &source,
        &[
            "motion(Point{x:5,y:-1})",
            "difference(30)",
            "motion(Point{x:2,y:7})",
            "motion(Point{x:1,y:2})",
            "difference(33)",
        ],
    );
    assert!(t.contains("stage\tdy.previous = 7"));
    assert_eq!(t.matches("state\tdx.previous = 0").count(), 2);
    assert_eq!(t.matches("state\tdy.previous = 0").count(), 2);
    assert!(t.contains("state\tprevious = 30"));
    assert_eq!(
        transfers(&t),
        [
            ("commit", "motion = Motion { dx: 5, dy: -1 }"),
            ("commit", "difference = 30"),
            ("reset", "motion · Assertion"),
            ("commit", "motion = Motion { dx: 1, dy: 2 }"),
            ("commit", "difference = 3"),
        ]
    );
}

#[test]
fn inner_faults_are_assertions_outer_faults_have_their_own_kind() {
    let source = "fn inner(x:u8)->bool
        requires { x != 2 }
        ensures { x != 3 }
        { return true; }
        fn outer(x:u8)->bool
        requires { x != 1 }
        ensures { x != 4 }
        { return x == 0 || inner(x); }";
    let t = run(
        source,
        &[
            "outer(0)", "outer(1)", "outer(2)", "outer(3)", "outer(4)", "inner(2)", "inner(3)",
        ],
    );
    assert_eq!(t.matches("\tcall\tinner").count(), 5);
    assert_eq!(
        transfers(&t),
        [
            ("commit", "outer = true"),
            ("reset", "outer · Precondition"),
            ("reset", "outer · Assertion"),
            ("reset", "outer · Assertion"),
            ("reset", "outer · Postcondition"),
            ("reset", "inner · Precondition"),
            ("reset", "inner · Postcondition")
        ]
    );
    assert!(evaluate(source, &calls(&["outer(3)"]))
        .unwrap_err()
        .contains("Assertion"));
    assert!(test_program(source, "test guards { refuse outer(1); }").is_ok());
    assert!(test_program(source, "test guards { refuse outer(2); }").is_err());
}

#[test]
fn the_while_bound_is_observable_and_not_silent_truncation() {
    let src = include_str!("../programs/varint.cw").replace("limit 2", "limit 1");
    let t = run(&src, &["encode(16384)", "encode(16383)"]);
    assert!(t.contains("16\t1\tlimit\tcondition still true"));
    assert_eq!(
        transfers(&t),
        [
            ("reset", "encode · Assertion"),
            (
                "commit",
                "encode = Encoded { bytes: [255, 127, 0], used: 2 }"
            )
        ]
    );
}

#[test]
fn canonical_types_and_optional_values_do_not_expose_unused_payloads() {
    let src = "enum Kind { A, B }
        type Tag = Kind;
        struct Pair { kind: Kind, bits: [bool;2] }
        type Alias = Pair;
        fn swap(x:Alias) -> Pair
            ensures { result.kind == x.kind }
        { return Alias { bits:[x.bits[1],x.bits[0]], kind:x.kind }; }
        fn get_one(i:i8) -> u8?? {
            return get([some(19),none(u8)],i);
        }
        fn wide(x:i32) -> i32 { return x % -1; }";
    let t = run(
        src,
        &[
            "swap(Alias{bits:[true,false], kind:Tag.B})",
            "get_one(-1)",
            "get_one(0)",
            "get_one(1)",
            "wide(-2147483648)",
        ],
    );
    assert_eq!(
        transfers(&t),
        [
            (
                "commit",
                "swap = Pair { kind: Kind.B, bits: [false, true] }"
            ),
            ("commit", "get_one = none"),
            ("commit", "get_one = some(some(19))"),
            ("commit", "get_one = some(none)"),
            ("commit", "wide = 0")
        ]
    );
}

#[test]
fn project_locations_count_empty_lines_and_one_join_per_unit() {
    let p = Project::load(
        "source types.cw\nsource functions.cw\nsource main.cw".into(),
        |name| {
            Ok(match name {
                "types.cw" => "type Small = int[1..=4];\r\n",
                "functions.cw" => "// no trailing LF\nfn pass(x: Small) -> Small { return x; }",
                _ => "\nfn call(x: Small) -> Small { return pass(x); }",
            }
            .into())
        },
    )
    .unwrap();
    let input = calls(&["call(3)"]);
    let human = p.trace_calls(&input, false).unwrap();
    assert!(human.contains("functions.cw:2"));
    assert!(human.contains("main.cw:2"));
    let frames = p.trace_calls(&input, true).unwrap();
    assert!(frames.starts_with("6\t0\tcall\tcall\n"));
    assert!(frames.contains("4\t1\tcall\tpass"));
    assert_eq!(frames, trace_calls(p.source(), &input, true).unwrap());
    assert!(p.trace_calls(&calls(&["call(5)"]), true).is_err());
}

#[test]
fn no_unchecked_or_unbounded_trace_requests() {
    let src = "fn ident(x:u8) -> u8 {return x;}";
    for input in [
        vec![],
        vec!["ident(1)".to_owned(); 4097],
        calls(&["ident(-1)"]),
        calls(&["unknown(1)"]),
    ] {
        assert!(trace_calls(src, &input, false).is_err());
    }
    let many = vec!["motion(Point{x:0,y:0})".to_string(); 2100];
    assert!(
        trace_calls(include_str!("../programs/motion.cw"), &many, true)
            .unwrap_err()
            .contains("1 MiB")
    );
}
