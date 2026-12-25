//! Source generations that can contribute to a returned value in a trace.
//! Keep only the extrema, not a claim that every generation between them
//! occurs. Both data branches and the selector contribute. A constant
//! initial value, a clock read and a fallback have no sampled ancestor.
use crate::{
    core::{Fault, Op, STATES},
    Program,
};

#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub(super) struct Sources(Option<(i64, i64)>);

impl Sources {
    pub(super) fn sample(k: i64) -> Self {
        Self(Some((k, k)))
    }

    fn join(self, other: Self) -> Self {
        match (self.0, other.0) {
            (None, _) => other,
            (_, None) => self,
            (Some((a, b)), Some((c, d))) => Self(Some((a.min(c), b.max(d)))),
        }
    }

    pub(super) fn endpoints(self) -> Option<(i64, i64)> {
        self.0
    }
}

#[derive(Default)]
pub(super) struct Tracker {
    cells: [Sources; STATES],
}

impl Tracker {
    pub(super) fn observe(&mut self, p: &Program, input: Sources, status: Fault) -> Sources {
        if status != Fault::Ok {
            *self = Self::default();
            return Sources::default();
        }
        let mut next = self.cells;
        let mut registers = [Sources::default(); 256];
        let mut out = Sources::default();
        for (pc, op) in p.code.iter().enumerate() {
            let at = |i: u8| registers[usize::from(i)];
            registers[pc] = match *op {
                Op::Input(_) => input,
                Op::Old(k) => self.cells[usize::from(k)],
                Op::Clock(_) | Op::Const(_) | Op::Require(_) | Op::Assert(_) | Op::Ensure(_) => {
                    Sources::default()
                }
                Op::Not(i) => at(i),
                Op::Binary(_, x, y) => at(x).join(at(y)),
                Op::Select(c, x, y) => at(c).join(at(x)).join(at(y)),
                Op::Next(k, r) => {
                    next[usize::from(k)] = at(r);
                    at(r)
                }
                Op::Write(_, r) => {
                    out = out.join(at(r));
                    at(r)
                }
            };
        }
        self.cells = next;
        out
    }
}
