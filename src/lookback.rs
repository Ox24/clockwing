//! Causal input windows for clock-aware programs. Keep the largest lag
//! per source. In the proof Lean independently retains every distinct lag.
use crate::{
    compiler::Kind,
    core::{Op, STATES},
    Check, Profile, Program,
};
use std::fmt::Write;

#[derive(Clone, Copy)]
struct Sources([Option<i64>; STATES + 1]);
const EMPTY: Sources = Sources([None; STATES + 1]);

impl Sources {
    fn one(k: usize) -> Self {
        let mut d = EMPTY;
        d.0[k] = Some(0);
        d
    }
    fn with(mut self, other: Self) -> Self {
        for (x, y) in self.0.iter_mut().zip(other.0) {
            *x = (*x).max(y);
        }
        self
    }
    fn shift(mut self, n: u32) -> Self {
        for x in self.0.iter_mut().flatten() {
            *x += i64::from(n);
        }
        self
    }
}

struct Graph {
    writers: [Sources; STATES],
    visiting: [bool; STATES],
    bounds: [Option<i64>; STATES],
}

impl Graph {
    fn solve(&mut self, deps: Sources) -> Option<i64> {
        let mut longest = deps.0[STATES].unwrap_or(0);
        for (i, &lag) in deps.0[..STATES].iter().enumerate() {
            let Some(lag) = lag else { continue };
            if self.visiting[i] {
                return None;
            }
            let prior = if let Some(d) = self.bounds[i] {
                d
            } else {
                self.visiting[i] = true;
                let d = self.solve(self.writers[i])?;
                self.visiting[i] = false;
                self.bounds[i] = Some(d);
                d
            };
            longest = longest.max(lag + 1 + prior);
        }
        Some(longest)
    }
}

/// A candidate depth and per-writer bounds for a finite input history.
pub struct Lookback {
    pub depth: i64,
    bounds: [Option<i64>; STATES],
}

pub fn lookback(p: &Program) -> Option<Lookback> {
    let mut regs = Vec::<Sources>::new();
    let mut g = Graph {
        writers: [EMPTY; STATES],
        visiting: [false; STATES],
        bounds: [None; STATES],
    };
    let mut outputs = EMPTY;
    for (i, &op) in p.code.iter().enumerate() {
        let reg = |k: u8| regs[k as usize];
        let deps = match op {
            Op::Input(_) => Sources::one(STATES),
            Op::Old(k) => Sources::one(k as usize),
            Op::Const(_) | Op::Clock(_) | Op::Require(_) | Op::Assert(_) | Op::Ensure(_) => EMPTY,
            Op::Not(k) => reg(k),
            Op::Binary(_, x, y) => reg(x).with(reg(y)),
            Op::Select(c, x, y) => reg(c).with(reg(x)).with(reg(y)),
            Op::Next(k, x) => {
                g.writers[k as usize] = reg(x);
                reg(x)
            }
            Op::Write(_, x) => {
                outputs = outputs.with(reg(x));
                reg(x)
            }
        };
        // Summarize only the decision. Private count and origin cells do
        // not become available as names in the source language.
        let summary = p.blocks.iter().find_map(|block| match block.kind {
            Kind::Delay { cap, .. } if usize::from(block.output) == i => {
                Some(reg(block.source).shift(cap))
            }
            _ => None,
        });
        regs.push(summary.unwrap_or(deps));
    }
    Some(Lookback {
        depth: g.solve(outputs)?,
        bounds: g.bounds,
    })
}

pub fn history_rules() -> String {
    let mut s = String::new();
    for file in [
        include_str!("../proofs/IR.lean"),
        include_str!("../proofs/Timer.lean"),
        include_str!("../proofs/Templates.lean"),
        include_str!("../proofs/Blocks.inc"),
        include_str!("../proofs/Weighted.inc"),
    ] {
        s.push_str(
            &file
                .replacen("import Std", "", 1)
                .replacen("import IR", "", 1),
        );
        s.push('\n');
    }
    s
}

/// Reconstruct the IR, the timer summaries and a checkable upper bound.
pub fn history_certificate(p: &Program, h: &Profile, i: usize) -> Check<String> {
    let Lookback { depth, bounds } = lookback(p).ok_or("cyclic input dependence")?;
    let j = p.clock().ok_or("expected a clocked task")?;
    let pot = bounds
        .iter()
        .map(|b| b.map_or("none".into(), |x| format!("some {x}")))
        .collect::<Vec<_>>()
        .join(", ");
    let summaries = p
        .blocks
        .iter()
        .filter_map(|block| match block.kind {
            Kind::Delay { duration, cap } => Some(format!(
                "⟨{}, {}, {}, {duration}, {cap}⟩",
                block.first_slot, block.source, block.cell
            )),
            _ => None,
        })
        .collect::<Vec<_>>()
        .join(", ");
    let mut s = String::new();
    let period = p.period;
    let data = crate::words(p, h)?;
    let listing = crate::vc::listing(p);
    writeln!(
        s,
        "
def words{i} : List Nat := {data:?}
def depth{i} : Nat := {depth}
namespace Clocked{i}
open ClockwingWeighted
{listing}
theorem image_matches : words{i} = ClockwingIR.encode {period} {} {} {} {} {} {} program := by decide
def bounds : Bounds := [{pot}]
def summaries : List Summary := [{summaries}]
theorem checks : certified {period} {j} program summaries bounds depth{i} = true := by decide
#print axioms image_matches
#print axioms checks
end Clocked{i}
open Clocked{i} ClockwingWeighted in
theorem lookback{i} (t : Nat)
    (dep : Uses (graph summaries program).writers (graph summaries program).outputs t) :
    t ≤ depth{i} :=
  sound {period} {j} program summaries bounds depth{i} checks t dep
#print axioms lookback{i}",
        h.phase, p.deadline, p.fresh, h.commit,h.jitter,crate::analyze(p,h).cost
    )
    .unwrap();
    Ok(s)
}
