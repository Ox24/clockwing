use clockwing_lang::system::{Arrival, Dispatch, Manifest, Run, System};
use clockwing_lang::Check;

const STREAMS: &str = include_str!("../events/streams.cws");
const HOST: &str = include_str!("../events/events.host");
const RECEIVER: &str = include_str!("../programs/stream.cw");
const ROUTE: &str = include_str!("../programs/packets.cw");

fn load(manifest: Manifest, host: &str, stream: &str) -> Check<System> {
    System::build(manifest, |name| {
        Ok(match name {
            "../programs/packets.cw" => ROUTE,
            "../programs/stream.cw" => stream,
            "events.host" => host,
            _ => return Err(format!("unknown label {name}")),
        }
        .to_string())
    })
}
fn build(raw: &str) -> Check<System> {
    load(Manifest::events(raw.to_owned())?, HOST, RECEIVER)
}
fn job(release: u64, handler: usize) -> Arrival {
    Arrival {
        release,
        handler,
        actual: None,
    }
}

#[test]
fn legal_simultaneous_releases_in_both_orders() {
    let events = build(STREAMS).unwrap();
    let mut fifo = events.fifo().unwrap();
    assert_eq!(fifo.burst(), 52108);
    let orders = [[0, 1], [1, 0]];
    for (n, [a, b]) in orders.into_iter().cycle().take(4000).enumerate() {
        let t = 750000 * n as u64;
        let d = fifo.push(job(t, a)).unwrap();
        assert_eq!(d.pending, 1);
        assert_eq!(d.start, t + 3000);
        let last = fifo.push(job(t, b)).unwrap();
        assert_eq!(last.pending, 2);
        assert_eq!(last.start, d.finish + 3000);
        assert_eq!(last.response, 52108);
        assert_eq!(
            last.margin,
            events.jobs[b].limits.deadline_ns - fifo.burst()
        );
    }
}

#[test]
fn equality_reuses_capacity_and_failed_calls_do_not_advance_the_model() {
    let events = build(STREAMS).unwrap();
    let mut fifo = events.fifo().unwrap();
    let d = fifo.push(job(100, 0)).unwrap();
    assert_eq!(d.finish, 26112);
    for a in [
        job(500099, 0),
        job(99, 1),
        job(201, 2),
        job(u64::MAX, 1),
        Arrival {
            actual: Some(Run {
                setup: 3001,
                service: 1,
            }),
            ..job(40000, 1)
        },
        Arrival {
            actual: Some(Run {
                setup: 0,
                service: 23097,
            }),
            ..job(40000, 1)
        },
    ] {
        assert!(fifo.push(a).is_err());
    }
    let next = Arrival {
        actual: Some(Run {
            setup: 0,
            service: 10000,
        }),
        ..job(26112, 1)
    };
    assert_eq!(
        fifo.push(next).unwrap(),
        Dispatch {
            pending: 1,
            start: 26112,
            finish: 36112,
            response: 10000,
            margin: 200000
        }
    );
    assert!(fifo.push(job(500100, 0)).is_ok());
    assert!(fifo.push(job(776112, 1)).is_ok());
    assert!(fifo
        .push(job(u64::MAX - 3000, 0))
        .unwrap_err()
        .contains("handoff time overflow"));
}

#[test]
fn one_ns_over_jitter_breaks_the_shared_guarantee() {
    let tight = STREAMS.replace("fifo 3000", "fifo 5952");
    let e = build(&tight).unwrap();
    let mut fifo = e.fifo().unwrap();
    fifo.push(job(0, 1)).unwrap();
    assert_eq!(fifo.push(job(0, 0)).unwrap().start, 35000);
    let problem = build(&tight.replace("entry 6000", "entry 6001")).unwrap_err();
    assert!(
        problem.contains("35001 ns for start jitter") && problem.contains("deficit 1 ns"),
        "{problem}"
    );
    let each = load(
        Manifest::events(STREAMS.to_string()).unwrap(),
        &HOST.replace("35", "10"),
        RECEIVER,
    );
    assert!(each.unwrap_err().contains("start jitter"));
    assert!(build(&STREAMS.replace("131072", "131071"))
        .unwrap_err()
        .contains("131072"));
    assert!(build(&STREAMS.replace("fifo 3000", "fifo 4294967295"))
        .unwrap_err()
        .contains("deadline"));
}

#[test]
fn protocols_remain_distinct() {
    assert!(Manifest::parse(STREAMS.to_string()).is_err());
    let periodic = Manifest::parse(STREAMS.split_once('\n').unwrap().1.into()).unwrap();
    assert!(load(periodic, HOST, RECEIVER)
        .unwrap_err()
        .contains("periodic"));
    for time in ["every 750us", ""] {
        let code = RECEIVER.replace("sporadic 750us", time);
        assert!(load(Manifest::events(STREAMS.into()).unwrap(), HOST, &code)
            .unwrap_err()
            .contains("sporadic"));
    }
    for bad in [
        "",
        "fifo",
        "fifo -1",
        "fifo 3 extra",
        "fifo 4294967296",
        "system 10",
    ] {
        assert!(build(&STREAMS.replace("fifo 3000", bad)).is_err());
    }
    let script = build(&STREAMS.replace("3000", "3000 # #eval unknownName"))
        .unwrap()
        .certificate()
        .unwrap();
    assert!(!script.contains("unknownName"));
    assert!(script.contains("theorem fifo : Layout setup entries"));
    assert_eq!(script.matches("theorem from_source : Delivered").count(), 2);
    assert!(!script.contains("sorry") && !script.contains("native_decide"));
}

#[test]
fn repeated_file_labels_are_distinct_flows() {
    let raw = STREAMS.replace("../programs/stream.cw", "../programs/packets.cw");
    let e = build(&raw).unwrap();
    let mut fifo = e.fifo().unwrap();
    assert_eq!(fifo.push(job(0, 0)).unwrap().response, 26012);
    assert_eq!(fifo.push(job(0, 1)).unwrap().response, 52024);
    let timeline = e
        .simulate("0 1\n0 0\n500000 0 0 0 # instantaneous")
        .unwrap();
    assert!(timeline.contains("500000 0 1 500000 500000 0 160000"));
}

#[test]
fn human_trace_errors_report_lines() {
    let events = build(STREAMS).unwrap();
    for row in [
        "0",
        "-1 0",
        "0 unknown",
        "500000 1 0",
        "500000 1 x 5",
        "0 2",
        "1 0",
        "1 1 0 0 0",
    ] {
        let err = events
            .simulate(&format!("# title\n0 0\n{row}"))
            .unwrap_err();
        assert!(err.starts_with("line 3: "), "{row} {err}");
    }
    assert!(events.simulate("\n# empty\n").is_err());
    let replay = events
        .simulate(include_str!("../events/arrivals.txt"))
        .unwrap();
    assert_eq!(replay.lines().count(), 9);
    assert!(replay.contains("1500000 0 2 1529096 1552108 52108 107892"));
}
