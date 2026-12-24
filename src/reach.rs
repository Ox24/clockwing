//! Exact enumeration of a finite transition system, with a refusal budget.
use crate::{core::*, Check, Program};
use std::collections::BTreeMap;

#[derive(Debug, PartialEq, Eq)]
pub struct Coverage {
    pub states: usize,
    pub transitions: usize,
    pub refused: usize,
}

pub fn prove(p: &Program, limit: usize) -> Check<Coverage> {
    let task = p.task(0);
    let mut states = vec![(task.initial, None::<(usize, Vec<i32>)>)];
    let mut visited = BTreeMap::from([(task.initial, 0)]);
    let mut pos = 0;
    let mut count = 0;
    let mut refused = 0;
    while pos < states.len() {
        let mut enabled = false;
        let mut values: Vec<_> = p.inputs.iter().map(|(_, port)| port.low).collect();
        loop {
            if count >= limit {
                return Err(format!("INCONCLUSIVE after {count} transitions (budget)"));
            }
            let mut machine = Machine::from_reachable(&task, states[pos].0);
            let input = p.image(&values)?;
            let result = machine.prepare(&task, &input, Stamp::default()).finish(0);
            count += 1;
            if result.fault == Fault::Precondition {
                refused += 1;
            } else if result.fault != Fault::Ok {
                let mut trace = vec![values];
                let mut k = pos;
                while let Some((parent, ref row)) = states[k].1 {
                    trace.push(row.clone());
                    k = parent;
                }
                trace.reverse();
                return Err(format!(
                    "{:?} after {} scans, input trace {trace:?}",
                    result.fault,
                    trace.len()
                ));
            } else {
                enabled = true;
            }
            let new = *machine.state();
            if let std::collections::btree_map::Entry::Vacant(slot) = visited.entry(new) {
                slot.insert(states.len());
                states.push((new, Some((pos, values.clone()))));
            }
            let mut carry = true;
            for (value, (_, port)) in values.iter_mut().zip(&p.inputs).rev() {
                if *value < port.high {
                    *value += 1;
                    carry = false;
                    break;
                }
                *value = port.low;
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
