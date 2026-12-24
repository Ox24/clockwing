use clockwing_lang::{core::*, *};
const SRC: &str = include_str!("../examples/diverter.cw");
const PAC: &str = include_str!("../profiles/pac.host");
const LOCAL: &str = include_str!("../profiles/local.host");

fn snippet(body: &str) -> String {
    format!("task Test period 1000 deadline 500 fresh 500\ninput x : int[-3, 5] at 0\noutput y : int[-20, 20] at 0 fallback 0\n{body}")
}
fn rejects(body: &str, reason: &str) {
    let e = compile(&snippet(body)).unwrap_err();
    assert!(e.contains(reason), "{body} got {e}");
}

#[test]
fn syntax_and_names() {
    for (b, e) in [
        ("write y = z", "unknown value"),
        ("let true = x", "reserved"),
        ("let x = true", "duplicate"),
        ("write z = x", "unknown destination"),
        ("loop z = false", "unsupported"),
        ("write y = 2 garbage", "unexpected token"),
        ("write y = 2 +", "end of line"),
        ("write y = (2", "end of line"),
        ("write y = 0.1", "unexpected token"),
        ("write y = ☃", "ASCII"),
        ("write y = x\nwrite y = x", "duplicate writer"),
        ("next y = x", "wrong"),
        ("state n : bool = false\nwrite y = x", "missing writer"),
        ("let z = x", "missing writer"),
        ("assert x", "mismatch"),
        ("write y = select(true, 4, false)", "differ"),
        ("write y = select(1, x, x)", "mismatch"),
        ("write y = true + 1", "incompatible"),
        ("write y = min(false, true)", "incompatible"),
        ("assert x && x", "require bool"),
    ] {
        rejects(b, e)
    }
}
#[test]
fn range_faults() {
    for (b, e) in [
        ("write y = x * x", "escapes"),
        ("write y = 1 / x", "zero"),
        ("write y = select(true, 1, 1 / 0)", "zero"),
        ("write y = -2147483648 / -1", "overflow"),
        ("write y = 2147483647 + x", "overflow"),
        ("write y = -2147483648 * -2147483648", "overflow"),
        ("write y = 2147483648", "outside i32"),
        ("state s : int[2,1] = 2", "range"),
        ("state s : int[1,2] = 0", "outside"),
        ("output z : int[1,2] at 5 fallback 3", "outside"),
        ("state s : int[0,9] = 0\nnext s = s + 1", "escapes"),
        ("state s : bool = 1", "true or false"),
    ] {
        rejects(b, e)
    }
    let p = compile(&snippet("write y = min(20, max(-20, x * x))")).unwrap();
    assert_eq!(prove(&p, 9).unwrap().transitions, 9);
}
#[test]
fn memory_layout_and_limits() {
    assert_eq!(WORKSPACE, 1280);
    rejects("input z : bool at 3", "overlapping");
    rejects("output z : int[0,1] at 3 fallback 0", "overlapping");
    rejects("input z : int[0,9] at 125", "exceeds");
    rejects("input z : bool at 4294967295", "exceeds");
    rejects(&("assert true\n".repeat(128) + "write y = x"), "256");
    rejects(
        &format!("write y = {}1{}", "(".repeat(50), ")".repeat(50)),
        "nesting",
    );
    let cells = (0..17)
        .map(|k| format!("state a{k} : bool = true\n"))
        .collect::<String>();
    rejects(&cells, "16 state");
    assert!(compile(&" ".repeat(65537)).is_err());
    let p = compile(&snippet("input z : int[-1,1] at 124\nwrite y = x + z")).unwrap();
    let buffer = p.image(&[-3, -1]).unwrap();
    assert_eq!(&buffer[..4], &[253, 255, 255, 255]);
    assert_eq!(&buffer[124..], &[255; 4]);
}
#[test]
fn precedence_and_signed_division() {
    let p = compile(&snippet(
        "assert -7 / 3 == -2 && 2 + 3 * 4 == 14 && !false || false\nwrite y = (10 - 3 - 1) / -2",
    ))
    .unwrap();
    let h = Profile::parse(LOCAL).unwrap();
    assert_eq!(
        replay(&p, &h, "0 0 1 0 1 43 -3").unwrap(),
        "cycle fault y\n0 Ok -3\n"
    );
}
#[test]
fn simultaneous_state_and_initialization() {
    let p = compile(&snippet(
        "state a : int[1,2] = 1\nstate b : int[1,2] = 2\nnext a = b\nnext b = a\nwrite y = a",
    ))
    .unwrap();
    let h = Profile::parse(LOCAL).unwrap();
    assert_eq!(
        replay(&p, &h, "0 0 1 0 1 43 -3\n1 1 1 0 1 43 2").unwrap(),
        "cycle fault y @a @b\n0 Ok 1 2 1\n1 Ok 2 1 2\n"
    );
}
#[test]
fn exploration_is_complete_or_refuses() {
    let p = compile(SRC).unwrap();
    assert_eq!(
        prove(&p, 16),
        Ok(Coverage {
            states: 2,
            refused: 0,
            transitions: 16
        })
    );
    assert!(prove(&p, 15).unwrap_err().contains("INCONCLUSIVE"));
    let q = compile(&SRC.replace("assert !open || (ready && !blocked)", "assert !open")).unwrap();
    let e = prove(&q, 16).unwrap_err();
    assert!(
        e.contains("failed on release 2") && e.contains("[[1, 1, 0], [1, 1, 0]]"),
        "{e}"
    );
    let z=compile("task One period 500 deadline 500 fresh 500\noutput out : bool at 0 fallback false\nwrite out = true").unwrap();
    assert_eq!(prove(&z, 1).unwrap().transitions, 1);
}
#[test]
fn all_examples() {
    for (src, h, trace) in [
        (SRC, PAC, include_str!("../traces/diverter.trace")),
        (
            include_str!("../examples/thermal.cw"),
            LOCAL,
            include_str!("../traces/thermal.trace"),
        ),
        (
            include_str!("../examples/level.cw"),
            LOCAL,
            include_str!("../traces/level.trace"),
        ),
        (
            include_str!("../examples/envelope.cw"),
            LOCAL,
            include_str!("../traces/envelope.trace"),
        ),
    ] {
        let p = compile(src).unwrap();
        let host = Profile::parse(h).unwrap();
        analyze(&p, &host).require().unwrap();
        let s = replay(&p, &host, trace).unwrap();
        assert!(s.contains("0 Ok"));
    }
}
#[test]
fn fault_precedence_and_exact_boundaries() {
    let p = compile(SRC).unwrap();
    let task = p.task(10);
    let mut m = Machine::new(&task);
    let input = p.image(&[1, 1, 0]).unwrap();
    for (stamp, elapsed, expected) in [
        (
            Stamp {
                start: 1,
                age: 241,
                ..Stamp::default()
            },
            170,
            Fault::Ok,
        ),
        (
            Stamp {
                start: 1,
                age: 242,
                ..Stamp::default()
            },
            170,
            Fault::Stale,
        ),
        (Stamp::default(), 171, Fault::Late),
        (Stamp::default(), u32::MAX, Fault::Late),
        (
            Stamp {
                start: 3,
                ..Stamp::default()
            },
            2,
            Fault::Clock,
        ),
        (
            Stamp {
                age: u32::MAX,
                ..Stamp::default()
            },
            0,
            Fault::Stale,
        ),
        (
            Stamp {
                expected: 1,
                ..Stamp::default()
            },
            171,
            Fault::Sequence,
        ),
        (
            Stamp {
                invalid: true,
                expected: 1,
                ..Stamp::default()
            },
            171,
            Fault::Invalid,
        ),
    ] {
        m.prepare(&task, &input, Stamp::default()).finish(20);
        let r = m.prepare(&task, &input, stamp).finish(elapsed);
        assert_eq!(r.fault, expected);
        if expected == Fault::Ok {
            assert_eq!(r.output[..2], [1, 0]);
        } else {
            assert_eq!(*r.output, task.fallback);
            assert_eq!(*m.state(), task.initial);
        }
    }
}
#[test]
fn assertion_after_staged_writes_resets_everything() {
    let p = compile(&SRC.replace("assert !open || (ready && !blocked)", "assert !open")).unwrap();
    let task = p.task(10);
    let mut m = Machine::new(&task);
    let input = p.image(&[1, 1, 0]).unwrap();
    m.prepare(&task, &input, Stamp::default()).finish(20);
    let r = m.prepare(&task, &input, Stamp::default()).finish(20);
    assert_eq!(r.fault, Fault::Assertion);
    assert_eq!(*r.output, task.fallback);
    assert_eq!(*m.state(), task.initial);
}
#[test]
fn malformed_traces_are_errors() {
    let p = compile(SRC).unwrap();
    let h = Profile::parse(PAC).unwrap();
    for s in [
        "",
        "# hi",
        "0 0 1 2 3 4 1 0",
        "0 0 1 2 3 4 1 0 300",
        "0 0 2 1 2 3 0 0 0",
        "0 -1 1 2 3 4 0 0 0",
    ] {
        assert!(replay(&p, &h, s).is_err());
    }
}
