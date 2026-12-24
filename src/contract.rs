//! Ask if an implementation could choose different results and still meet
//! the written obligations, for identical inputs, old state and clock.
//! The checker is offline. No choice or solver runs in the task.
use crate::{core::Op, Check, Program};
use std::fmt::Write;

mod finite;
pub use finite::{cases, explore};

#[cfg(not(target_arch = "wasm32"))]
mod proof;
#[cfg(not(target_arch = "wasm32"))]
pub use proof::library;
#[cfg(not(target_arch = "wasm32"))]
mod symbolic;
#[cfg(not(target_arch = "wasm32"))]
pub use symbolic::{analyze, query};

#[derive(Debug, Copy, Clone, PartialEq, Eq)]
pub enum Scope {
    Outputs,
    Transition,
}

impl Scope {
    fn observes(self, op: Op) -> bool {
        matches!(op, Op::Write(..)) || self == Self::Transition && matches!(op, Op::Next(..))
    }

    fn label(self) -> &'static str {
        match self {
            Self::Outputs => "output values",
            Self::Transition => "outputs and next state",
        }
    }
}

fn observation(p: &Program, op: Op) -> Option<(i32, i32)> {
    match op {
        Op::Input(q) => Some((q.low, q.high)),
        Op::Clock(j) => Some((0, j as i32)),
        Op::Old(k) => Some(p.state_ranges[k as usize]),
        _ => None,
    }
}

fn destination(p: &Program, op: Op) -> Option<(i32, i32)> {
    match op {
        Op::Write(q, _) => Some((q.low, q.high)),
        Op::Next(k, _) => Some(p.state_ranges[k as usize]),
        _ => None,
    }
}

fn name(p: &Program, op: Op) -> String {
    match op {
        Op::Input(q) => p.inputs.iter().find(|i| i.1 == q).unwrap().0.clone(),
        Op::Old(k) => format!("old {}", p.states[k as usize]),
        Op::Clock(_) => "snapshot offset".into(),
        Op::Next(k, _) => format!("next {}", p.states[k as usize]),
        Op::Write(q, _) => p.outputs.iter().find(|i| i.1 == q).unwrap().0.clone(),
        _ => unreachable!(),
    }
}

fn row(p: &Program, r: &[i32], input: bool) -> String {
    let labels: Vec<_> = p
        .code
        .iter()
        .enumerate()
        .filter_map(|(i, &op)| {
            if (if input {
                observation(p, op)
            } else {
                destination(p, op)
            })
            .is_some()
            {
                Some(format!("{} = {}", name(p, op), r[i]))
            } else {
                None
            }
        })
        .collect();
    if labels.is_empty() {
        "no input or state".into()
    } else {
        labels.join(", ")
    }
}

fn seeded(p: &Program, env: &[i32]) -> bool {
    p.code.iter().enumerate().all(|(i, op)| match *op {
        Op::Old(k) => p.initial[k as usize] == env[i],
        _ => true,
    })
}

#[derive(Debug)]
struct Different {
    context: Vec<i32>,
    actual: Vec<i32>,
    alternative: Vec<i32>,
}

impl Different {
    fn describe(&self, p: &Program, scope: Scope) -> String {
        let mut text = format!("The contract allows different {}.\n", scope.label());
        writeln!(text, "Same conditions · {}", row(p, &self.context, true)).unwrap();
        writeln!(text, "Program · {}", row(p, &self.actual, false)).unwrap();
        writeln!(
            text,
            "Also permitted · {}",
            row(p, &self.alternative, false)
        )
        .unwrap();
        let change = p
            .code
            .iter()
            .enumerate()
            .filter(|&(i, &op)| scope.observes(op) && self.actual[i] != self.alternative[i])
            .map(|(i, &op)| format!("{} on line {}", name(p, op), p.lines[i]))
            .collect::<Vec<_>>()
            .join(", ");
        writeln!(text, "Different · {change}").unwrap();
        if seeded(p, &self.context) {
            text.push_str("The previous state is the initial state.");
        } else {
            text.push_str(
                "The previous state lies inside the declared ranges. Reachability is unknown.",
            );
        }
        text
    }
}

/// A solver result includes a concrete admissible input at initialization.
/// Private fields keep the source of a proof proposal and its data together.
#[cfg(not(target_arch = "wasm32"))]
#[derive(Debug)]
pub struct Analysis<'a> {
    program: &'a Program,
    scope: Scope,
    initial: Vec<i32>,
    different: Option<Different>,
}

#[cfg(not(target_arch = "wasm32"))]
impl Analysis<'_> {
    pub fn determined(&self) -> bool {
        self.different.is_none()
    }
    pub fn describe(&self) -> String {
        let p = self.program;
        match &self.different {
            Some(w)=>w.describe(p,self.scope),
            None=>format!("The contract determines the {} for every admissible input and previous state.\nAdmitted initial case · {}",
                self.scope.label(),row(p,&self.initial,true)),
        }
    }
}

/// Re-evaluate the implementation or a complete assignment to its writers.
/// A failed requirement excludes a context. A false assertion or postcondition
/// excludes a result. Arithmetic and assignment failures exclude results too.
fn evaluate(
    p: &Program,
    context: &[i32],
    choice: Option<&[i32]>,
    r: &mut [i32],
) -> Result<bool, usize> {
    let mut fail = None;
    for (i, &op) in p.code.iter().enumerate() {
        let get = |k: u8| r[k as usize];
        r[i] = match op {
            Op::Input(_) | Op::Old(_) | Op::Clock(_) => {
                let (lo, hi) = observation(p, op).unwrap();
                if !(lo..=hi).contains(&context[i]) {
                    return Err(i);
                }
                context[i]
            }
            Op::Const(v) => v,
            Op::Not(k) => 1 - get(k),
            Op::Binary(b, l, h) => b.apply(get(l), get(h)).ok_or(i)?,
            Op::Select(c, t, f) => get(if get(c) == 1 { t } else { f }),
            Op::Next(_, k) | Op::Write(_, k) => {
                let v = choice.map_or_else(|| get(k), |x| x[i]);
                let (lo, hi) = destination(p, op).unwrap();
                if !(lo..=hi).contains(&v) {
                    return Err(i);
                }
                v
            }
            Op::Require(k) => {
                if get(k) != 1 {
                    return Ok(false);
                }
                0
            }
            Op::Assert(k) | Op::Ensure(k) => {
                if get(k) != 1 {
                    fail.get_or_insert(i);
                }
                0
            }
        };
    }
    fail.map_or(Ok(true), Err)
}
