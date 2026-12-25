//! Ask if an implementation could choose different results and still meet
//! the written obligations, for identical inputs, old state and clock.
//! The checker is offline. No choice or solver runs in the task.
use crate::{core::Op, Check, Program};
use std::fmt::Write;

mod finite;
mod group;
pub use finite::{candidate, cases, examine, examine_with, explore};
pub use group::{Group, LibrarySource};
/// Shared offline and browser bound for a single functional search.
pub const MAX_CASES: usize = 500_000;

#[cfg(not(target_arch = "wasm32"))]
mod proof;
#[cfg(not(target_arch = "wasm32"))]
pub use proof::{library, refutation};
#[cfg(not(target_arch = "wasm32"))]
mod symbolic;
#[cfg(not(target_arch = "wasm32"))]
pub use symbolic::{analyze, counterexample, counterexample_with, query};

#[derive(Debug, Copy, Clone, PartialEq, Eq)]
pub enum Scope {
    Outputs,
    Transition,
    PackedOutputs,
    PackedTransition,
}

impl Scope {
    fn include_state(self) -> bool {
        matches!(self, Self::Transition | Self::PackedTransition)
    }

    fn packed(self) -> bool {
        matches!(self, Self::PackedOutputs | Self::PackedTransition)
    }

    fn observes(self, op: Op) -> bool {
        matches!(op, Op::Write(..)) || self.include_state() && matches!(op, Op::Next(..))
    }

    fn tags(self, p: &Program, pc: usize) -> &[(usize, i32)] {
        if self.packed() {
            return &[];
        }
        p.payloads.get(&pc).map_or(&[], Vec::as_slice)
    }

    // Clear inactive payloads in the comparison only. Tags are writers
    // too, so none and some(0) remain distinguishable. Both alternatives
    // must independently satisfy the full, unprojected obligations.
    fn differs(self, p: &Program, pc: usize, a: &[i32], b: &[i32]) -> bool {
        if !self.observes(p.code[pc]) {
            return false;
        }
        let tags = self.tags(p, pc);
        let visible = |v: &[i32]| {
            if tags.iter().all(|&(k, expected)| v[k] == expected) {
                v[pc]
            } else {
                0
            }
        };
        visible(a) != visible(b)
    }

    fn label(self) -> &'static str {
        match self {
            Self::Outputs => "output values",
            Self::Transition => "outputs and next state",
            Self::PackedOutputs => "packed output values",
            Self::PackedTransition => "packed outputs and next state",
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
            .filter(|&(i, _)| scope.differs(p, i, &self.actual, &self.alternative))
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
pub(crate) fn evaluate(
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

/// A violation obtained from concrete evaluation. The register index, model
/// and source travel together. Export never reconstructs them from a message.
pub struct Violation<'a> {
    program: &'a Program,
    source: Option<&'a str>,
    context: &'a [i32],
    pc: usize,
}

/// A self-contained test which failed on the exact obligation after a
/// successful prefix. It makes no claim about the intended return value.
#[derive(Debug)]
pub struct Regression {
    pub suite: String,
    pub calls: usize,
    pub last: String,
    pub searched: usize,
}

impl Violation<'_> {
    /// Preserve the inexpensive single-call diagnostic for normal checks.
    pub fn describe(&self, project: Option<&crate::project::Project>) -> String {
        self.report(project, false).0
    }

    /// Search only on request. The text is still a failure diagnostic, even
    /// if a useful regression has been obtained.
    pub fn reproduce(
        &self,
        project: Option<&crate::project::Project>,
    ) -> (String, Option<Regression>) {
        self.report(project, true)
    }

    fn report(
        &self,
        project: Option<&crate::project::Project>,
        search: bool,
    ) -> (String, Option<Regression>) {
        let Self {
            program: p,
            source,
            context,
            pc,
        } = *self;
        let line = p.lines[pc];
        let kind = p
            .checks
            .get(&pc)
            .map(String::as_str)
            .unwrap_or(match p.code[pc] {
                Op::Ensure(_) => "postcondition",
                Op::Assert(_) => "assertion",
                _ => "arithmetic or destination range",
            });
        let location = |n: usize| {
            project.and_then(|proj| proj.location(n)).map_or_else(
                || format!("line {n}"),
                |(file, _, row)| format!("{file}:{row}"),
            )
        };
        // Keep the first linked row for the command-line diagnostic renderer.
        let mut why = format!(
            "counterexample · {} · line {line} · {kind} · slot {pc}",
            p.name
        );
        if let Some(text) = source.and_then(|s| s.lines().nth(line.saturating_sub(1))) {
            let excerpt: String = text
                .trim()
                .chars()
                .filter(|c| !c.is_control())
                .take(200)
                .collect();
            if !excerpt.is_empty() {
                write!(why, "\n  {excerpt}").unwrap()
            }
        }
        let mut origin = format!("{} · {kind} at {} · slot {pc}", p.name, location(line));
        for call in p
            .functions
            .iter()
            .skip(1)
            .rev()
            .filter(|f| (f.start..f.end).contains(&pc))
        {
            let at = location(call.line);
            write!(why, "\n  called {} on {at}", call.name).unwrap();
            write!(origin, "\n// Called {} at {at}", call.name).unwrap();
        }
        if let Some(call) = p.owner(pc) {
            write!(why, "\n  instance {}", call.path).unwrap();
            write!(origin, "\n// Instance {}", call.path).unwrap();
        }
        let initial = seeded(p, context);
        let mut saved = None;
        if let Some(src) = source.filter(|_| !p.functions.is_empty() && (initial || search)) {
            match crate::compiler::reproduce(src, p, context, pc, &origin) {
                Ok(case) => saved = Some(case),
                Err(message) if search => write!(why, "\nNo test exported · {message}").unwrap(),
                Err(_) => (),
            }
        }
        if search || !initial {
            write!(why, "\nConditions · {}", row(p, context, true)).unwrap();
        }
        match &saved {
            Some(case) if initial => {
                write!(why, "\nReproduce from initialization with {}", case.last).unwrap();
            }
            Some(case) => {
                write!(
                    why,
                    "\nReproduced from initialization in {} calls · {} transitions searched\n\
                     Failing call · {}",
                    case.calls, case.searched, case.last
                )
                .unwrap();
            }
            None if initial && !search => {
                write!(why, "\nAt initialization · {}", row(p, context, true)).unwrap();
            }
            None if !initial && !search => {
                why.push_str("\nThe previous state is in range. Reachability is unknown.");
            }
            None => (),
        }
        (why, saved)
    }
}

/// Substitute only the output ports. Preserve the implementation's next
/// state and check the whole obligation list on the modified assignment.
pub(crate) fn probe(
    p: &Program,
    args: &[i32],
    candidate: &[i32],
) -> Check<(Vec<i32>, Option<usize>)> {
    if p.inputs.len() != args.len() || p.outputs.len() != candidate.len() || p.clock().is_some() {
        return Err("unexpected shape for a function call".into());
    }
    let mut context = vec![0; p.code.len()];
    let mut writers = Vec::new();
    for (pc, op) in p.code.iter().enumerate() {
        match *op {
            Op::Input(q) => {
                let k = p
                    .inputs
                    .iter()
                    .position(|x| x.1 == q)
                    .ok_or("missing function input")?;
                context[pc] = args[k];
            }
            Op::Old(k) => context[pc] = p.initial[k as usize],
            Op::Write(q, _) => {
                let k = p
                    .outputs
                    .iter()
                    .position(|x| x.1 == q)
                    .ok_or("missing function output")?;
                writers.push((k, pc));
            }
            _ => (),
        }
    }
    writers.sort_unstable();
    if writers.iter().map(|(k, _)| *k).ne(0..candidate.len()) {
        return Err("expected one assignment per result field".into());
    }
    let mut actual = vec![0; p.code.len()];
    match evaluate(p, &context, None, &mut actual) {
        Ok(true) => (),
        Ok(false) => return Err("The call violates a precondition.".into()),
        Err(pc) => {
            return Err(format!(
                "The implementation violates a constraint on line {}.",
                p.lines[pc]
            ))
        }
    }
    let mut choices = actual.clone();
    let mut returns = Vec::new();
    for (k, pc) in writers {
        returns.push(actual[pc]);
        choices[pc] = candidate[k];
    }
    let failed = match evaluate(p, &context, Some(&choices), &mut actual) {
        Ok(true) => None,
        Ok(false) => return Err("The candidate violates a precondition.".into()),
        Err(pc) => Some(p.lines[pc]),
    };
    Ok((returns, failed))
}
