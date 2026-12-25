//! Source-level counterexamples. A solver may choose any old cells in
//! range, including cells that no sequence of calls can establish. Search
//! from initialization and then check the *printed* test independently.
use super::*;
use crate::contract::Regression;
use std::fmt::Write;

const SEARCH_LIMIT: usize = 32_768;

fn literal(f: &Function, words: &[i32]) -> Check<String> {
    if f.params.iter().map(|(_, t)| t.size()).sum::<usize>() != words.len() {
        return Err("unexpected argument layout".into());
    }
    let mut values = words.iter().copied();
    let args = f
        .params
        .iter()
        .map(|(_, t)| render(t, &mut values, true))
        .collect::<Vec<_>>();
    Ok(format!("{}({})", f.name, args.join(", ")))
}

// Enumerate *source* inputs. Under an inactive tag only the default payload
// is representable. Moving to a different tag is allowed once the previous
// payload has wrapped back to that default. The rightmost field varies first.
fn advance(t: &Type, xs: &mut [i32]) -> bool {
    match t {
        Type::Scalar(ty) => {
            xs[0] = if xs[0] == ty.hi { ty.lo } else { xs[0] + 1 };
            xs[0] != 0.clamp(ty.lo, ty.hi)
        }
        Type::Optional(t) => {
            if xs[0] == 1 && advance(t, &mut xs[1..]) {
                return true;
            }
            xs[0] ^= 1;
            xs[0] == 1
        }
        Type::Enum(e) => {
            let mut start = 1;
            for (index, ty) in &e.payloads {
                let end = start + ty.size();
                if *index == xs[0] as usize && advance(ty, &mut xs[start..end]) {
                    return true;
                }
                start = end;
            }
            xs[0] = (xs[0] + 1) % e.cases.len() as i32;
            xs[0] != 0
        }
        Type::Record(_, fields) => carry(fields, xs),
        Type::Array(_, ty) => xs
            .rchunks_exact_mut(ty.size())
            .any(|field| advance(ty, field)),
    }
}

fn carry(fields: &[(String, Type)], xs: &mut [i32]) -> bool {
    let mut end = xs.len();
    for (_, ty) in fields.iter().rev() {
        let start = end - ty.size();
        if advance(ty, &mut xs[start..end]) {
            return true;
        }
        end = start;
    }
    false
}

struct Node {
    state: State,
    parent: usize,
    input: Vec<i32>,
}

/// A common delay register holds the last sample verbatim. If even one
/// pass over all input words would exceed the search budget, try the old
/// tuple as an ordinary input first. Reparse it to canonicalize absent
/// payloads. It has no authority to initialize a cell.
fn direct_input(module: &Module, f: &Function, p: &Program, wanted: &State) -> Option<Vec<i32>> {
    if p.inputs.len() != p.states.len() {
        return None;
    }
    let mut width = 1u64;
    for ((_, q), &value) in p.inputs.iter().zip(wanted) {
        if !(q.low..=q.high).contains(&value) {
            return None;
        }
        width = width.saturating_mul((i64::from(q.high) - i64::from(q.low) + 1) as u64);
    }
    if width <= SEARCH_LIMIT as u64 {
        return None;
    }
    let text = literal(f, &wanted[..p.inputs.len()]).ok()?;
    let (_, args) = parse::invocation(module, &text).ok()?;
    arguments(f, &args).ok()
}

fn step(p: &Program, old: State, input: &[i32]) -> Check<Option<State>> {
    let task = p.task(0);
    let mut m = Machine::from_reachable(&task, old);
    let image = p.image(input)?;
    let ok = m.prepare(&task, &image, Stamp::default()).finish(0).fault == Fault::Ok;
    Ok(ok.then(|| *m.state()))
}

// Each visited state owns one parent edge, never a cloned prefix. A rejected
// input or contract fault resets to the seed, which already has depth zero.
// Such edges can be omitted from a shortest successful prefix.
fn history(
    module: &Module,
    p: &Program,
    f: &Function,
    wanted: State,
) -> Check<(Vec<Vec<i32>>, usize)> {
    if wanted == p.initial {
        return Ok((Vec::new(), 0));
    }
    let mut nodes = vec![Node {
        state: p.initial,
        parent: 0,
        input: vec![],
    }];
    let mut seen = BTreeSet::from([p.initial]);
    let mut current = 0;
    let mut trials = 0;
    if let Some(probe) = direct_input(module, f, p, &wanted) {
        trials += 1;
        if step(p, p.initial, &probe)? == Some(wanted) {
            return Ok((vec![probe], trials));
        }
    }
    let mut input = p
        .inputs
        .iter()
        .map(|(_, q)| 0.clamp(q.low, q.high))
        .collect::<Vec<_>>();
    while current < nodes.len() {
        loop {
            if trials == SEARCH_LIMIT {
                return Err(format!(
                    "history search reached {trials} transitions. Reachability is unknown."
                ));
            }
            trials += 1;
            // Each restored state came from this initialized machine. Never
            // restore a state supplied by the checker or by a test file.
            if let Some(next) = step(p, nodes[current].state, &input)?.filter(|s| seen.insert(*s)) {
                if next == wanted {
                    let mut path = vec![input];
                    while current != 0 {
                        if path.len() >= 4095 {
                            return Err("history exceeds the 4096-call test limit".into());
                        }
                        path.push(nodes[current].input.clone());
                        current = nodes[current].parent;
                    }
                    path.reverse();
                    return Ok((path, trials));
                }
                nodes.push(Node {
                    state: next,
                    parent: current,
                    input: input.clone(),
                });
            }
            if !carry(&f.params, &mut input) {
                break;
            }
        }
        current += 1;
    }
    Err(format!(
        "no successful call history reaches these exact cells (states visited {}, transitions tried {trials}).",
        nodes.len()
    ))
}

fn observations(p: &Program, context: &[i32]) -> Check<(Vec<i32>, State)> {
    if context.len() != p.code.len() {
        return Err("incomplete observations".into());
    }
    let mut prior = p.initial;
    for (&op, &value) in p.code.iter().zip(context) {
        if let Op::Old(k) = op {
            prior[k as usize] = value;
        }
    }
    let input = p
        .inputs
        .iter()
        .map(|(_, port)| {
            p.code
                .iter()
                .position(|op| *op == Op::Input(*port))
                .map(|k| context[k])
                .ok_or_else(|| "missing argument observation".to_owned())
        })
        .collect::<Check<_>>()?;
    Ok((input, prior))
}

// Reconstruct the observations of the final *source call*. Inactive payloads
// can differ from the original model. The same instruction must still fail,
// even when several instances or unrolled checks share a line and fault code.
fn check_last(p: &Program, state: State, actual: &[i32]) -> Check<(usize, Fault)> {
    let image = p.image(actual)?;
    let mut context = vec![0; p.code.len()];
    for (i, &op) in p.code.iter().enumerate() {
        context[i] = match op {
            Op::Input(q) => q.read(&image),
            Op::Old(k) => state[k as usize],
            _ => 0,
        };
    }
    let pc = match crate::contract::evaluate(p, &context, None, &mut vec![0; p.code.len()]) {
        Err(pc) => pc,
        Ok(false) => return Err("the final call is outside the precondition".into()),
        Ok(true) => return Err("the final call satisfies its obligations".into()),
    };
    match p.code[pc] {
        Op::Ensure(_) => Ok((pc, Fault::Postcondition)),
        Op::Assert(_) => Ok((pc, Fault::Assertion)),
        Op::Binary(..) => Ok((pc, Fault::Arithmetic)),
        _ => Err("this failure cannot be expressed as a function test".into()),
    }
}

pub(crate) fn reproduce(
    source: &str,
    p: &Program,
    context: &[i32],
    pc: usize,
    origin: &str,
) -> Check<Regression> {
    let module = parse::program(source)?;
    if !module.scope.public(&p.name) {
        return Err("private helper — explore an exported caller for a public regression".into());
    }
    let f = module
        .functions
        .iter()
        .find(|f| f.name == p.name)
        .ok_or("missing failed function")?;
    // Check layout before indexing arrays, even for an external library
    // caller passing a Program that does not belong to this source.
    let actual = expanded(&module)?
        .into_iter()
        .find(|q| q.name == p.name)
        .ok_or("missing definition")?;
    if p.code != actual.code
        || p.lines != actual.lines
        || p.initial != actual.initial
        || p.inputs != actual.inputs
        || p.states != actual.states
        || p.clock().is_some()
    {
        return Err("source and witness layouts disagree".into());
    }
    let (input, prior) = observations(p, context)?;
    let last = literal(f, &input)?;
    let (history, searched) = history(&module, p, f, prior)?;
    let calls = history.len() + 1;
    let mut text = format!("// {origin}\ntest replay_{}_{} {{\n", p.lines[pc], pc);
    for input in &history {
        writeln!(text, "    accept {};", literal(f, input)?).unwrap();
        if text.len() > 65536 {
            return Err("history exceeds the 64 KiB test limit".into());
        }
    }
    writeln!(text, "    accept {last};\n}}").unwrap();
    let suite = format_source(&text)?;
    let (steps, found) = group(&module, &suite)?;
    if found.name != p.name || steps.len() != calls {
        return Err("incomplete test history".into());
    }
    let (slot, state) = replay(source, &module, found, p, &steps)?;
    if slot != pc || state != prior {
        return Err("the printed test did not reproduce the same state and obligation".into());
    }
    Ok(Regression {
        suite,
        calls,
        last,
        searched,
    })
}

fn group<'m>(module: &'m Module, suite: &str) -> Check<(Vec<parse::Expectation>, &'m Function)> {
    let mut groups = parse::suite(module, suite).map_err(|why| format!("test {why}"))?;
    if groups.len() != 1 {
        return Err("expected exactly one test group".into());
    }
    let (_, steps) = groups.pop().unwrap();
    let first = steps.first().ok_or("expected a call")?;
    let function = module
        .functions
        .iter()
        .find(|f| f.name == first.name)
        .ok_or("unknown function in test")?;
    if !steps
        .iter()
        .all(|s| s.name == first.name && matches!(s.expected, parse::Outcome::Accept))
    {
        return Err("expected only 'accept' calls to one function".into());
    }
    Ok((steps, function))
}

fn replay(
    source: &str,
    module: &Module,
    f: &Function,
    p: &Program,
    steps: &[parse::Expectation],
) -> Check<(usize, State)> {
    let mut interpreter = interpret::Session::new(source, None)?;
    let mut machines = Machines::new();
    let mut result = None;
    for (i, step) in steps.iter().enumerate() {
        let expected = if i + 1 == steps.len() {
            let state = machines.get(&p.name).map_or(p.initial, |(_, m)| *m.state());
            let (pc, fault) = check_last(p, state, &arguments(f, &step.args)?)?;
            result = Some((pc, state));
            fault
        } else {
            Fault::Ok
        };
        // Runs the source interpreter and the register machine, comparing
        // typed outputs, retained state, fault classification and reset.
        let reply = invoke(
            module,
            &mut machines,
            &mut interpreter,
            step.name.clone(),
            step.args.clone(),
        )?;
        if reply.fault != expected {
            return Err(format!(
                "call {} expected {expected:?}, got {:?}",
                i + 1,
                reply.fault
            ));
        }
    }
    result.ok_or_else(|| "missing failing call".into())
}

/// A proposed violation for a single-owner sequence. This report is the
/// result of replay, not yet a theorem. Lean reads the source and test
/// independently and must derive the same instruction number.
#[derive(Debug)]
pub struct FailingTest {
    pub name: String,
    pub slot: usize,
    pub line: usize,
    pub calls: usize,
}

pub fn failing_test(source: &str, suite: &str) -> Check<FailingTest> {
    let module = parse::program(source)?;
    let (steps, f) = group(&module, suite)?;
    let p = expanded(&module)?
        .into_iter()
        .find(|p| p.name == f.name)
        .ok_or("unknown test function")?;
    let (slot, _) = replay(source, &module, f, &p, &steps)?;
    Ok(FailingTest {
        name: p.name,
        slot,
        line: p.lines[slot],
        calls: steps.len(),
    })
}
