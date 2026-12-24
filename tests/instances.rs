use clockwing_lang::core::{Fault, Machine, Op, Stamp};
use clockwing_lang::*;

const MERGE: &str = include_str!("../blocks/merge.cw");
const PAIR: &str = include_str!("../blocks/pair.cw");
const STEREO: &str = include_str!("../blocks/stereo.cw");
const WHOLE: &str = "block Hold
input x : int[-3,3]
output y : int[-3,3]
state last : int[-3,3] = 2
next last = x
write y = last
ensures result(y) == last
end
task Check period 200 deadline 100 fresh 100
input a : int[-2,2] at 0
output value : int[-3,3] at 0 fallback -3
use one = Hold(x = a + 1)
write value = one.y
";

fn local() -> Profile {
    Profile::parse(include_str!("../profiles/local.host")).unwrap()
}

#[test]
fn agreement_with_separate_two_lane_automaton() {
    let p = compile(MERGE).unwrap();
    let task = p.bind(&local()).unwrap();
    assert_eq!(
        prove(&p, 64).unwrap(),
        Coverage {
            states: 8,
            transitions: 64,
            refused: 0
        }
    );
    assert_eq!(
        p.states,
        ["line.westFirst", "line.w.previous", "line.e.previous"]
    );
    assert_eq!(p.instances.len(), 3);
    assert_eq!(p.instances[0].cells, 0..3);
    assert_eq!(p.instances[1].cells, 1..2);
    assert_eq!(p.instances[2].cells, 2..3);
    assert_eq!(p.owner(5).unwrap().path, "line");
    assert_eq!(p.owner(6).unwrap().path, "line.w");
    assert_eq!(p.owner(15).unwrap().path, "line.e");
    assert_eq!(p.owner(41).unwrap().path, "line");
    assert!(p.owner(42).is_none());
    assert_eq!(p.lines[9], 7);
    assert_eq!(p.lines[18], 7);
    assert!(p.listing().contains("cell 2  line.e.previous = 0"));
    for bits in 0u8..64 {
        let [first, west, east, w, e, c] = std::array::from_fn(|i| (bits >> i) & 1 != 0);
        let mut state = task.initial;
        state[..3].copy_from_slice(&[first.into(), west.into(), east.into()]);
        let mut vm = Machine::from_reachable(&task, state);
        let input = p.image(&[w.into(), e.into(), c.into()]).unwrap();
        let r = vm.prepare(&task, &input, Stamp::default()).finish(170);
        let (want_w, want_e) = (west && w && c, east && e && c);
        let (send_w, send_e, new_first) = match (want_w, want_e) {
            (true, true) => (first, !first, !first),
            (x, y) => (x, y, first),
        };
        assert_eq!(r.fault, Fault::Ok);
        assert_eq!(r.output[..2], [u8::from(send_w), u8::from(send_e)]);
        assert_eq!(
            vm.state()[..3],
            [i32::from(new_first), i32::from(w && c), i32::from(e && c)]
        );
    }
}

#[test]
fn nested_requirement_is_a_callers_obligation() {
    let p = compile(&MERGE.replace("east = east && clear", "east = east")).unwrap();
    assert!(!p.code.iter().any(|op| matches!(op, Op::Require(_))));
    assert_eq!(
        p.code
            .iter()
            .filter(|op| matches!(op, Op::Assert(_)))
            .count(),
        2
    );
    let diagnostic = prove(&p, 64).unwrap_err();
    assert!(
        diagnostic.contains("Assertion failed on release 1")
            && diagnostic.contains("line 7 in Merge.line.e (Confirm at line 22)")
            && diagnostic.contains("inputs: west=0, east=1, clear=0")
            && diagnostic
                .contains("previous state: line.westFirst=1, line.w.previous=0, line.e.previous=0"),
        "{diagnostic}"
    );
    let query = witness(&p);
    for term in [
        "check_line_7.line.w",
        "check_line_7.line.e",
        "next_line.w.previous",
    ] {
        assert!(query.contains(term), "{term}");
    }
    let trace = "1 1 1 0 0 40 1 1 1\n2 2 1 0 0 40 1 1 1\n3 3 1 0 0 40 1 1 0";
    // The west instance has already staged its update on scan 3.
    let r = replay(&p, &local(), trace).unwrap();
    assert!(r.ends_with("3 Assertion 0 0 1 0 0\n"), "{r}");
    let guarded = compile(&MERGE.replace("use line", "requires clear\nuse line")).unwrap();
    assert_eq!(prove(&guarded, 64).unwrap().refused, 32);
    assert!(replay(&guarded, &local(), trace)
        .unwrap()
        .ends_with("3 Precondition 0 0 1 0 0\n"));
}

#[test]
fn independent_initialization_and_atomic_reset() {
    let p = compile(WHOLE).unwrap();
    assert_eq!(p.initial[0], 2);
    let q = compile(
        "task Check period 200 deadline 100 fresh 100
input a : int[-2,2] at 0
output value : int[-3,3] at 0 fallback -3
let newValue = a + 1
state cell : int[-3,3] = 2
next cell = newValue
ensures result(cell) == newValue",
    )
    .unwrap_err();
    assert!(q.contains("missing writer"));
    let q = compile(
        "task Check period 200 deadline 100 fresh 100
input a : int[-2,2] at 0
output value : int[-3,3] at 0 fallback -3
let newValue = a + 1
state cell : int[-3,3] = 2
next cell = newValue
assert cell == cell
write value = cell",
    )
    .unwrap();
    let mut ops = q.code.clone();
    for op in &mut ops {
        if let Op::Assert(x) = op {
            *op = Op::Ensure(*x);
        }
    }
    assert_eq!(p.code, ops);
    assert_eq!(p.initial, q.initial);
    assert_eq!(p.fallback, q.fallback);
    let r = replay(
        &p,
        &local(),
        "1 1 1 0 0 50 -2\n2 2 1 0 0 90 2\n3 3 1 0 0 91 0\n4 4 1 0 0 50 2",
    )
    .unwrap();
    assert_eq!(
        r,
        "cycle fault value @one.last\n1 Ok 2 -1\n2 Ok -1 3\n3 Late -3 2\n4 Ok 2 3\n"
    );
    let r = replay(
        &compile(STEREO).unwrap(),
        &local(),
        include_str!("../blocks/stereo.trace"),
    )
    .unwrap();
    assert!(r.contains(
        "3 Ok 900 899 0 900 899\n4 Input 0 0 1 0 0\n5 Ok 325 30 0 325 30\n6 Stale 0 0 1 0 0"
    ));
}

#[test]
fn both_delay_templates_share_one_clock_and_no_private_cells() {
    let p = compile(PAIR).unwrap();
    assert_eq!(p.block_count(), 4);
    assert_eq!(p.clock(), Some(10));
    assert_eq!(
        p.code
            .iter()
            .filter(|op| matches!(op, Op::Clock(_)))
            .count(),
        1
    );
    assert_eq!(p.states.len(), 6);
    assert_eq!(p.instances[0].cells, 0..3);
    assert_eq!(p.instances[1].cells, 3..6);
    assert_eq!(lookback::lookback(&p).unwrap().depth, 4);
    let model = lean(&p, &local()).unwrap();
    assert!(model.contains("delayTemplate 3 1 0 1000 10 2000 3"));
    assert!(model.contains("delayTemplate 30 2 3 1000 10 2000 3"));
    let r = replay(&p, &local(), include_str!("../blocks/pair.trace")).unwrap();
    assert!(r.contains("4 Ok 1 1 1 1 3 1 1 3 0 1"));
    assert!(r.contains("9 Ok 1 0 1 0 3 0 1 0 0 0"));
    assert!(r.contains("10 Clock 0 0 0 0 0 0 0 0 0 0"));
    assert_eq!(
        prove(&p, 66704).unwrap(),
        Coverage {
            states: 1516,
            transitions: 66704,
            refused: 0
        }
    );
}

#[test]
fn alias_only_nested_blocks_own_no_storage_or_slots() {
    let p = compile(
        "block Forward
input x : bool
output y : bool
write y = x
end
block Wrap
input b : bool
output c : bool
use wire = Forward(x=b)
write c = wire.y
end
task T period 100 deadline 100 fresh 100
input s : bool at 0
output out : bool at 0 fallback false
use relay = Wrap(b=s)
write out = relay.c",
    )
    .unwrap();
    assert_eq!(p.code.len(), 2);
    assert_eq!(p.instances.len(), 2);
    for inst in &p.instances {
        assert_eq!(inst.inputs[0].1, 0);
        assert_eq!(inst.outputs[0].1, 0);
        assert!(inst.cells.is_empty() && inst.slots.is_empty());
    }
    assert_eq!(prove(&p, 2).unwrap().transitions, 2);
}

#[test]
fn reject_implicit_wiring_access_to_private_values_and_bad_types() {
    for (from, to, why) in [
        ("write y = last", "write y = a", "unknown value"),
        ("write y = last", "write y = x + 1", "escapes"),
        (
            "output y : int[-3,3]",
            "output y : int[-3,3] at 0 fallback 0",
            "unexpected token",
        ),
        (
            "input x : int[-3,3]",
            "input x : int[-3,3] at 0",
            "unexpected token",
        ),
        ("next last = x", "next value = x", "unknown destination"),
        (
            "next last = x",
            "next last = x\nnext last = x",
            "duplicate writer",
        ),
        ("next last = x", "", "missing writer"),
        ("next last = x", "clock jitter 0", "clock must"),
        ("x = a + 1", "x = true", "bool/int mismatch"),
        ("x = a + 1", "x = a + 2", "escapes"),
        ("x = a + 1", "z = 0", "unknown input"),
        ("x = a + 1", "", "missing argument"),
        ("x = a + 1", "x = a, x = a", "duplicate argument"),
        ("x = a + 1", "x = a,", "invalid or reserved"),
        ("x = a + 1", "x = one.y", "unknown block output"),
        ("one.y", "one.last", "unknown block output"),
        ("one.y", "one.x", "unknown block output"),
        ("one.y", "one", "unknown value"),
        ("one.y", "one.y.field", "unexpected token"),
        ("use one", "let one = a\nuse one", "duplicate name"),
        ("write value", "let one = 1\nwrite value", "duplicate name"),
        (
            "write value",
            "requires a == 0\nwrite value",
            "requires must precede",
        ),
        ("next last", "use saved = Hold(x=x)\nnext last", "recursion"),
        ("block Hold", "block Hold bad", "only a block name"),
        ("block Hold", "block bool", "reserved"),
        ("end\n", "", "missing 'end'"),
    ] {
        let msg = compile(&WHOLE.replace(from, to)).unwrap_err();
        assert!(msg.contains(why), "{to} should yield {why}, got {msg}");
    }
    // Unused definitions are checked independently of their callers.
    let base = "task T period 100 deadline 100 fresh 100\noutput y : bool at 0 fallback false\nwrite y = true";
    for body in [
        "output x : bool",
        "state bad : bool = false\nnext bad = true",
        "output y : bool\nwrite y = true\nassert unknown",
        "use u = Other()",
    ] {
        assert!(compile(&format!("block Unused\n{body}\nend\n{base}")).is_err());
    }
}

#[test]
fn named_arguments_and_specialization_are_hygienic() {
    let p = compile(MERGE).unwrap();
    let q = compile(&MERGE.replace(
        "request = east, clear = clear",
        "clear = clear, request = east",
    ))
    .unwrap();
    assert_eq!(p.code, q.code);
    assert_eq!(wasm(&p, &local()).unwrap(), wasm(&q, &local()).unwrap());
    assert!(compile(&MERGE.replace("line.sendWest", "line.w.ready")).is_err());
    assert!(compile(&MERGE.replace("line.sendWest", "line.westFirst")).is_err());
    let prefix = "block Base\noutput idle : bool\nwrite idle = false\nend\n";
    assert!(compile(&format!("{prefix}{prefix}{MERGE}"))
        .unwrap_err()
        .contains("duplicate block"));
    let p = compile(&format!("{prefix}{MERGE}")).unwrap();
    assert_eq!(p.code, q.code);
    assert_eq!(p.initial, q.initial);
}

#[test]
fn expansion_is_bounded_even_when_an_instance_costs_nothing() {
    let identity = "block Id\ninput x : bool\noutput y : bool\nwrite y = x\nend\n";
    let header = "task T period 100 deadline 100 fresh 100\ninput s : bool at 0\noutput led : bool at 0 fallback false\n";
    let mut many = format!("{identity}{header}");
    for i in 0..64 {
        many.push_str(&format!("use n{i} = Id(x=s)\n"));
    }
    let full = compile(&format!("{many}write led = n63.y")).unwrap();
    assert_eq!(full.code.len(), 2);
    assert_eq!(full.instances.len(), 64);
    assert!(
        compile(&format!("{many}use more = Id(x=s)\nwrite led = more.y"))
            .unwrap_err()
            .contains("64 expanded")
    );
    let mut chain = identity.to_string();
    let mut prev = String::from("Id");
    for i in 2..=13 {
        chain.push_str(&format!("block B{i}\ninput x : bool\noutput y : bool\nuse forward = {prev}(x=x)\nwrite y = forward.y\nend\n"));
        let result = compile(&format!(
            "{chain}{header}use last = B{i}(x=s)\nwrite led = last.y"
        ));
        if i == 13 {
            assert!(result.unwrap_err().contains("depth exceeds 12"));
        } else {
            assert_eq!(result.unwrap().instances.len(), i);
        }
        prev = format!("B{i}");
    }
    // Sharing definitions must not produce an exponential materialization.
    let mut diamond = identity.to_string();
    let mut prev = "Id".to_owned();
    for i in 1..=12 {
        diamond.push_str(&format!("block Split{i}\ninput x : bool\noutput y : bool\nuse a = {prev}(x=x)\nuse b = {prev}(x=a.y)\nwrite y = b.y\nend\n"));
        prev = format!("Split{i}");
    }
    assert!(compile(&format!("{diamond}{header}write led = s"))
        .unwrap_err()
        .contains("64 expanded"));
}

#[test]
fn state_input_and_code_budgets_are_charged_at_the_call() {
    let def = "block Sticky\ninput a : bool\nstate seen : bool = false\noutput z : bool\nnext seen = a\nwrite z = seen\nend\n";
    let header = "task T period 100 deadline 100 fresh 100\ninput s : bool at 0\noutput led : bool at 0 fallback false\n";
    let mut src = format!("{def}{header}");
    for i in 0..16 {
        src.push_str(&format!("use n{i} = Sticky(a=s)\n"));
    }
    assert_eq!(
        compile(&format!("{src}write led = n15.z"))
            .unwrap()
            .states
            .len(),
        16
    );
    assert!(
        compile(&format!("{src}use extra = Sticky(a=s)\nwrite led = n15.z"))
            .unwrap_err()
            .contains("17 of 16")
    );
    assert!(compile(
        &format!("{src}write led = n15.z").replace("input s", "clock jitter 0\ninput s")
    )
    .unwrap_err()
    .contains("15 of 14"));
    let body = "assert a\n".repeat(126);
    let load = def.replace("next seen", &format!("{body}next seen"));
    assert!(compile(&format!(
        "{load}{header}use x = Sticky(a=s)\nuse y = Sticky(a=s)\nwrite led = y.z"
    ))
    .unwrap_err()
    .contains("exceeds 256"));
    let too_many = (0..33)
        .map(|i| format!("input i{i} : bool\n"))
        .collect::<String>();
    assert!(compile(&format!(
        "block Wide\n{too_many}output b : bool\nwrite b = true\nend\n{header}write led = s"
    ))
    .unwrap_err()
    .contains("32 block inputs"));
}

#[test]
fn arguments_may_alias_a_prior_instance_and_shadow_names_are_local() {
    let prefix="block Latch\nstate x : bool = true\ninput enable : bool\noutput y : bool\nnext x = enable\nwrite y = x\nend\n";
    let p = compile(&format!(
        "{prefix}task T period 100 deadline 100 fresh 100
input x : bool at 0
output y : bool at 0 fallback false
use first = Latch(enable=x)
use second = Latch(enable=first.y)
write y = second.y"
    ))
    .unwrap();
    let r = replay(&p, &local(), "1 1 1 0 0 1 0\n2 2 1 0 0 1 0\n3 3 1 0 0 1 1").unwrap();
    assert_eq!(
        r,
        "cycle fault y @first.x @second.x\n1 Ok 1 0 1\n2 Ok 1 0 0\n3 Ok 0 1 0\n"
    );
    let task="task T period 100 deadline 100 fresh 100\noutput y : bool at 0 fallback false\nuse one = Tick()\nwrite y = one.y";
    let p=compile(&format!("block Tick\nstate a : bool = false\noutput y : bool\nnext a = !a\nwrite y = a\nend\n{task}")).unwrap();
    assert_eq!(prove(&p, 2).unwrap().states, 2);
}

#[test]
fn the_shortest_trace_reports_the_failing_copy_and_old_state() {
    // Fault both copies if they produce a pulse. Only the right history
    // becomes true on the lexicographically first counterexample.
    let broken = PAIR.replace(
        "ensures !result(pulse) || result(stable)",
        "ensures !result(pulse)",
    );
    let p = compile(&broken).unwrap();
    let msg = prove(&p, 70000).unwrap_err();
    assert!(msg.contains("Postcondition failed on release 3"), "{msg}");
    assert!(
        msg.contains("line 10 in Pair.right (Dwell at line 22)"),
        "{msg}"
    );
    assert!(msg.contains("inputs: a=0, b=1"), "{msg}");
    assert!(msg.contains("snapshot offset: 0 us"), "{msg}");
    assert!(msg.contains("previous state:"), "{msg}");
    let altered = MERGE.replace(
        "ensures !result(westGate) || (west && clear)",
        "ensures !result(westGate)",
    );
    let msg = prove(&compile(&altered).unwrap(), 64).unwrap_err();
    assert!(msg.contains("line 40 in Merge, slot"), "{msg}");
    assert!(msg.contains("line.w.previous=1"), "{msg}");
}
