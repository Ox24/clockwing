use clockwing_lang::{
    check_definitions, compile,
    core::{Fault, Machine, Stamp},
    project::{names, Project},
    test_program, Release,
};
use std::collections::VecDeque;
use std::path::Path;

fn example(name: &str) -> Project {
    let base = Path::new(env!("CARGO_MANIFEST_DIR")).join("projects/mailbox");
    let manifest = std::fs::read_to_string(base.join(format!("{name}.cwp"))).unwrap();
    Project::load(manifest, |n| {
        std::fs::read_to_string(base.join(n)).map_err(|why| why.to_string())
    })
    .unwrap()
}

#[test]
fn no_file_access_until_the_whole_manifest_is_valid() {
    for s in [
        "",
        "# sample",
        "source later",
        "source abc.cw #text\nsource abc.cw",
        "source ../ok.cw",
        "source A.cw",
        "source /work/file.cw",
        "source x\\y.cw",
        "source x:c.cw",
        "source foo.cw extra",
        "src a.cw",
        "source ok.cw\nsource nul.cw",
        "source com1.cw",
        "source prn.cw",
        "source lpt9.cw",
        "source a.cw\u{0}more",
        "source 1.cw",
        "source _name.cw",
    ] {
        assert!(Project::load(s.to_owned(), |_| panic!("unexpected read of {s:?}")).is_err());
    }
    assert!(names(&format!("source {}.cw", "a".repeat(49))).is_err());
    let list = (0..16)
        .map(|i| format!("source unit_{i}.cw\n"))
        .collect::<String>();
    assert_eq!(names(&list).unwrap().len(), 16);
    assert!(names(&(list + "source last.cw")).is_err());
    assert!(names(&("source foo.cw#".to_string() + &"a".repeat(16384))).is_err());
    assert!(Project::load("source a.cw".to_string(), |_| Ok("a".repeat(65535))).is_ok());
    assert!(Project::load("source a.cw".to_string(), |_| Ok("a".repeat(65536))).is_err());
    assert!(Project::load("source a.cw".to_string(), |_| Ok("".into())).is_err());
}

#[test]
fn linking_is_exact_including_comments_newlines_and_diagnostics() {
    let a = "// Ω\r\nfn square(x:i8)->i32 {return x*x;} // tail";
    let b = "fn unit(x:i8)->i32 {\r\n  return square(x)+bad;\n}\n";
    let x = Project::load(
        " # ordered\r\nsource a.cw#part one\nsource\tb.cw\n".into(),
        |n| Ok(if n == "a.cw" { a } else { b }.into()),
    )
    .unwrap();
    assert_eq!(x.source(), format!("{a}\n{b}\n"));
    let error = x.locate(check_definitions(x.source()).unwrap_err());
    assert!(error.starts_with("b.cw:2 ·"), "{error}");
}

#[test]
fn two_release_policies_share_one_tested_implementation() {
    for name in ["library", "periodic", "arrival"] {
        let project = example(name);
        let tests = include_str!("../projects/mailbox/cases.cwt");
        assert!(test_program(project.source(), tests)
            .unwrap()
            .contains("14 checks"));
    }
    let periodic = compile(example("periodic").source()).unwrap();
    let arrival = compile(example("arrival").source()).unwrap();
    assert_eq!(periodic.release, Release::Every);
    assert_eq!(arrival.release, Release::Sporadic);
    assert_ne!(periodic.deadline, arrival.deadline);
    assert_eq!(periodic.code, arrival.code);
}

// Compare a successful transaction against a queue from the standard library.
// The guest cannot call that library. Cover re-use after full and empty,
// clearing, and a real zero or 255 as the oldest message.
#[test]
fn compare_queue_and_restart_against_independent_model() {
    let p = compile(example("arrival").source()).unwrap();
    let task = p.task(0);
    for mut pattern in 0..4usize.pow(7) {
        let mut machine = Machine::new(&task);
        let mut queue = VecDeque::new();
        for _ in 0..7 {
            let (op, value) = match pattern % 4 {
                0 => (0, 0),
                1 => (0, 255),
                2 => (1, 0),
                _ => (2, 0),
            };
            pattern /= 4;
            let (status, payload) = match op {
                0 if queue.len() == 4 => (3, None),
                0 => {
                    queue.push_back(value);
                    (0, None)
                }
                1 => {
                    if let Some(x) = queue.pop_front() {
                        (1, Some(x))
                    } else {
                        (2, None)
                    }
                }
                _ => {
                    queue.clear();
                    (4, None)
                }
            };
            let args = p.image(&[op, value]).unwrap();
            let reply = machine.prepare(&task, &args, Stamp::default()).finish(0);
            let at = |i: usize| p.outputs[i].1.read(reply.output);
            assert_eq!(reply.fault, Fault::Ok);
            assert_eq!(
                (at(0), at(1), at(2), at(3)),
                (
                    status,
                    payload.is_some() as i32,
                    payload.unwrap_or(0),
                    queue.len() as i32
                )
            );
            assert_eq!(machine.state()[4], queue.len() as i32);
            assert!(queue.iter().eq(machine.state()[..queue.len()].iter()));
        }
        let args = p.image(&[0, 12]).unwrap();
        let reply = machine
            .prepare(&task, &args, Stamp::default())
            .finish(p.deadline + 1);
        assert_eq!(reply.fault, Fault::Late);
        assert_eq!(p.outputs[0].1.read(reply.output), 5);
        assert_eq!(&machine.state()[..5], &[0; 5]);
    }
}
