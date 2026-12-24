//! Clocked declarations expand into ordinary bounded slots. Slot zero is
//! the only clock read. There is no per-block allocation or callback.
use super::{Parser, Ty, Value, BOOL};
use crate::{
    core::{Bin, Op},
    Check,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Kind {
    Rise,
    Fall,
    Delay { duration: u32, cap: u32 },
}

#[derive(Debug, Clone)]
pub(crate) struct Block {
    pub name: String,
    pub kind: Kind,
    pub within: Option<u32>,
    pub source: u8,
    pub first_slot: usize,
    pub cell: usize,
    pub output: u8,
}

pub(crate) struct Latency {
    pub jobs: u64,
    pub first: u64,
    pub span: i64,
}

impl Block {
    // Latest first qualification, relative to the first high observation.
    // The last possible release can be forced only if the first observation
    // missed the preceding threshold by at least one integer tick.
    pub fn latency(&self, period: u32, jitter: u32) -> Option<Latency> {
        let Kind::Delay { duration, .. } = self.kind else {
            return None;
        };
        let (p, j, d) = (u64::from(period), u64::from(jitter), u64::from(duration));
        let jobs = (d + j).div_ceil(p);
        let first = ((jobs - 1) * p + 1).saturating_sub(d);
        Some(Latency {
            jobs,
            first,
            span: (jobs * p + j - first) as i64,
        })
    }

    pub fn describe(&self) -> String {
        let detail = match self.kind {
            Kind::Rise => "rising edge".into(),
            Kind::Fall => "falling edge".into(),
            Kind::Delay { duration, cap } => format!("delay {duration} us · counter 0..{cap}"),
        };
        format!(
            "{} · {detail} · input slot {} · block starts at {} · first cell {} · result slot {}\n",
            self.name, self.source, self.first_slot, self.cell, self.output
        )
    }
}

impl Parser<'_> {
    pub(super) fn binary(&mut self, op: Bin, a: Value, b: Value) -> Check<Value> {
        self.emit(Op::Binary(op, a.0, b.0), a.1.binary(op, b.1)?)
    }

    pub(super) fn select(&mut self, x: Value, y: Value, z: Value) -> Check<Value> {
        x.1.fits(BOOL)?;
        if y.1.bit != z.1.bit {
            return Err("select arms differ in type".into());
        }
        let ty = Ty {
            bit: y.1.bit,
            lo: y.1.lo.min(z.1.lo),
            hi: y.1.hi.max(z.1.hi),
        };
        self.emit(Op::Select(x.0, y.0, z.0), ty)
    }

    fn literal_slot(&mut self, n: i32) -> Check<Value> {
        self.emit(Op::Const(n), Ty::int(n.into(), n.into())?)
    }

    fn private_cell(&mut self, name: String, ty: Ty) -> Check<(u8, Value)> {
        let k = self.p.states.len();
        if k >= self.p.state_limit() {
            return Err("clocked blocks and ordinary state share 14 cells".into());
        }
        self.p.states.push(name);
        self.p.state_ranges.push((ty.lo, ty.hi));
        self.p.initial[k] = 0;
        Ok((k as u8, self.emit(Op::Old(k as u8), ty)?))
    }

    fn store_private(&mut self, k: u8, v: Value, ty: Ty) -> Check<()> {
        v.1.fits(ty)?;
        self.emit(Op::Next(k, v.0), ty)?;
        Ok(())
    }

    fn edge(&mut self, name: &str, x: Value, rising: bool) -> Check<(Kind, Value)> {
        let (index, last) = self.private_cell(format!("__{name}_previous"), BOOL)?;
        let (kind, positive, negative) = if rising {
            (Kind::Rise, x, last)
        } else {
            (Kind::Fall, last, x)
        };
        let inverse = self.emit(Op::Not(negative.0), BOOL)?;
        let out = self.binary(Bin::And, positive, inverse)?;
        self.store_private(index, x, BOOL)?;
        Ok((kind, out))
    }

    fn delay(&mut self, name: &str, x: Value, j: u32, d: u32) -> Check<(Kind, Value)> {
        if d == 0 {
            return Err("delay duration must be positive in microseconds".into());
        }
        let p = u64::from(self.p.period);
        let q = (u64::from(d) + u64::from(j)).div_ceil(p);
        if q + 1 > i32::MAX as u64 || q * p + u64::from(j) > i32::MAX as u64 {
            return Err(
                "delay needs a count or elapsed intermediate beyond signed 32-bit range".into(),
            );
        }
        let count_ty = Ty::int(0, q as i64)?;
        let time_ty = Ty::int(0, j.into())?;
        let (count, n) = self.private_cell(format!("__{name}_count"), count_ty)?;
        let (origin, first) = self.private_cell(format!("__{name}_start"), time_ty)?;
        let zero = self.literal_slot(0)?;
        let one = self.literal_slot(1)?;
        let period = self.literal_slot(p as i32)?;
        let limit = self.literal_slot(q as i32)?;
        let duration = self.literal_slot(d as i32)?;
        let now = (0, time_ty);
        // Subtract the actual first offset. On the first true sample it
        // equals this offset, even when the requested delay is below J.
        let empty = self.binary(Bin::Eq, n, zero)?;
        let base = self.select(empty, now, first)?;
        let nominal = self.binary(Bin::Mul, n, period)?;
        let at = self.binary(Bin::Add, nominal, now)?;
        let span = self.binary(Bin::Sub, at, base)?;
        let due = self.binary(Bin::Ge, span, duration)?;
        let out = self.binary(Bin::And, x, due)?;
        let plus_one = self.binary(Bin::Add, n, one)?;
        let capped = self.binary(Bin::Min, limit, plus_one)?;
        let pending = self.select(x, capped, zero)?;
        let saved = self.select(x, base, zero)?;
        self.store_private(count, pending, count_ty)?;
        self.store_private(origin, saved, time_ty)?;
        Ok((
            Kind::Delay {
                duration: d,
                cap: q as u32,
            },
            out,
        ))
    }

    pub(super) fn temporal(&mut self, form: &str, name: String) -> Check<()> {
        let j = self
            .p
            .clock()
            .ok_or("add 'clock jitter J' immediately after the task header to use timed blocks")?;
        self.want("=")?;
        let x = self.expr(0, 0)?;
        x.1.fits(BOOL)?;
        let first_slot = self.p.code.len();
        let cell = self.p.states.len();
        self.body = true;
        let (kind, result) = match form {
            "delay" => {
                self.want("for")?;
                let d = self.number()?;
                self.delay(&name, x, j, d)?
            }
            "rise" | "fall" => self.edge(&name, x, form == "rise")?,
            _ => unreachable!(),
        };
        let within = if form == "delay" && self.peek() == "within" {
            self.want("within")?;
            let budget = self.number()?;
            if budget == 0 {
                return Err("within must be positive in microseconds".into());
            }
            Some(budget)
        } else {
            None
        };
        self.names.insert(name.clone(), result);
        self.p.blocks.push(Block {
            name,
            kind,
            within,
            source: x.0,
            first_slot,
            cell,
            output: result.0,
        });
        Ok(())
    }
}
