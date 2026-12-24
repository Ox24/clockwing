//! Exact enumeration of a finite transition system, with a refusal budget.
use crate::{core::*, Check, Program};
use std::collections::BTreeMap;

#[derive(Debug, PartialEq, Eq)]
pub struct Coverage {
    pub states: usize,
    pub transitions: usize,
    pub refused: usize,
}

/// Recover a source location off the control path. With a fixed input,
/// state and stamp, every longer prefix preserves the first failing
/// instruction. The zero-cost explorer has no publication-time faults.
fn explain(
    p: &Program,
    old: State,
    ports: &[i32],
    input: &Image,
    stamp: Stamp,
    fault: Fault,
) -> String {
    use std::fmt::Write;
    let task = p.task(0);
    let at = |len| {
        let prefix = Task {
            code: &task.code[..len],
            ..p.task(0)
        };
        let mut machine = Machine::from_reachable(&prefix, old);
        machine
            .prepare(&prefix, input, stamp)
            .finish(stamp.start)
            .fault
    };
    let mut why = String::new();
    if !task.code.is_empty() && at(0) == Fault::Ok {
        let (mut lo, mut hi) = (0, task.code.len());
        while hi - lo > 1 {
            let mid = lo + (hi - lo) / 2;
            if at(mid) == Fault::Ok {
                lo = mid
            } else {
                hi = mid
            }
        }
        if at(hi) == fault {
            write!(why, "\nline {} in {}", p.lines[lo], p.name).unwrap();
            if let Some(call) = p.owner(lo) {
                write!(why, ".{} ({} at line {})", call.path, call.block, call.line).unwrap();
            }
            write!(why, ", slot {lo}").unwrap();
        }
    }
    let inputs = p
        .inputs
        .iter()
        .zip(ports)
        .map(|((name, _), v)| format!("{name}={v}"))
        .collect::<Vec<_>>();
    if !inputs.is_empty() {
        write!(why, "\ninputs: {}", inputs.join(", ")).unwrap()
    }
    if p.clock().is_some() {
        write!(why, "\nsnapshot offset: {} us", stamp.start).unwrap()
    }
    let state = p
        .states
        .iter()
        .zip(old)
        .map(|(name, v)| format!("{name}={v}"))
        .collect::<Vec<_>>();
    if !state.is_empty() {
        write!(why, "\nprevious state: {}", state.join(", ")).unwrap()
    }
    why
}

pub fn prove(p: &Program, limit: usize) -> Check<Coverage> {
    // Structural exploration covers all conforming observation sequences.
    // On an accepted prefix the hidden last job ID can always be renamed
    // together with its successor. A discontinuity would reset to the seed.
    let task = p.task(0);
    let clock = p.clock();
    let mut domains: Vec<_> = p.inputs.iter().map(|(_, x)| (x.low, x.high)).collect();
    if let Some(j) = clock {
        domains.push((0, j as i32));
    }
    let mut states = vec![(task.initial, None::<(usize, Vec<i32>)>)];
    let mut visited = BTreeMap::from([(task.initial, 0)]);
    let mut pos = 0;
    let mut count = 0;
    let mut refused = 0;
    while pos < states.len() {
        let mut enabled = false;
        let mut values: Vec<_> = domains.iter().map(|(low, _)| *low).collect();
        loop {
            if count >= limit {
                return Err(format!("INCONCLUSIVE after {count} transitions (budget)"));
            }
            let mut machine = Machine::from_reachable(&task, states[pos].0);
            let (ports, offsets) = values.split_at(p.inputs.len());
            let start = offsets.first().copied().unwrap_or(0) as u32;
            let stamp = Stamp {
                start,
                ..Stamp::default()
            };
            let input = p.image(ports)?;
            let result = machine.prepare(&task, &input, stamp).finish(start);
            count += 1;
            if result.fault == Fault::Precondition {
                refused += 1;
            } else if result.fault != Fault::Ok {
                let detail = explain(p, states[pos].0, ports, &input, stamp, result.fault);
                let mut trace = vec![values];
                let mut k = pos;
                while let Some((parent, ref row)) = states[k].1 {
                    trace.push(row.clone());
                    k = parent;
                }
                trace.reverse();
                let note = if clock.is_some() {
                    " (last field is snapshot offset)"
                } else {
                    ""
                };
                return Err(format!(
                    "{:?} failed on release {}, input trace{note} {trace:?}{detail}",
                    result.fault,
                    trace.len()
                ));
            } else {
                enabled = true;
            }
            let mut new = *machine.state();
            if clock.is_some() {
                new[CLOCK_ACTIVE] = 0;
                new[CLOCK_JOB] = 0;
            }
            if let std::collections::btree_map::Entry::Vacant(slot) = visited.entry(new) {
                slot.insert(states.len());
                states.push((new, Some((pos, values.clone()))));
            }
            let mut carry = true;
            for (value, &(low, high)) in values.iter_mut().zip(&domains).rev() {
                if *value < high {
                    *value += 1;
                    carry = false;
                    break;
                }
                *value = low;
            }
            if carry {
                break;
            }
        }
        if !enabled {
            return Err(format!(
                "no permitted inputs in reachable state {:?}",
                &states[pos].0[..p.states.len()]
            ));
        }
        pos += 1;
    }
    Ok(Coverage {
        states: states.len(),
        transitions: count,
        refused,
    })
}
