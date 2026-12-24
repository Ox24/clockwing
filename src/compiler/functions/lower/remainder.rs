//! Remainder has the dividend's sign. No extra opcode or wrapping
//! arithmetic enters the guest. A full-range dividend with a constant
//! divisor is split so that every intermediate is representable.
use super::*;

fn k(v: i32) -> Atom {
    Atom::literal(v, false)
}

fn short(a: Ty, b: Ty) -> bool {
    a.binary(Bin::Div, b)
        .and_then(|q| q.binary(Bin::Mul, b))
        .and_then(|p| a.binary(Bin::Sub, p))
        .is_ok()
}

impl Builder<'_> {
    fn residual(&mut self, a: Atom, b: Atom, line: usize) -> Check<Atom> {
        let q = self.bin(Bin::Div, a, b, line)?;
        let p = self.bin(Bin::Mul, q, b, line)?;
        let r = self.bin(Bin::Sub, a, p, line)?;
        let bound = (b.ty.lo.unsigned_abs().max(b.ty.hi.unsigned_abs()) - 1) as i32;
        // These projections are identities on the mathematical remainder.
        // Keep its useful static range even in the correlation-free IR.
        let lo = if a.ty.lo < 0 { -bound } else { 0 };
        let hi = if a.ty.hi > 0 { bound } else { 0 };
        let r = if r.ty.lo < lo {
            self.bin(Bin::Max, r, k(lo), line)?
        } else {
            r
        };
        if r.ty.hi > hi {
            self.bin(Bin::Min, r, k(hi), line)
        } else {
            Ok(r)
        }
    }

    pub(super) fn remainder(&mut self, a: Atom, b: Atom, line: usize) -> Check<Atom> {
        a.integer()?;
        b.integer()?;
        if b.ty.lo <= 0 && b.ty.hi >= 0 {
            return Err("remainder divisor may be zero".into());
        }
        if b.ty.lo == b.ty.hi && b.ty.lo.unsigned_abs() == 1 {
            return Ok(k(0));
        }
        if short(a.ty, b.ty) {
            return self.residual(a, b, line);
        }
        if b.ty.lo != b.ty.hi {
            return Err("remainder intermediate may overflow — narrow the operands or use a constant divisor".into());
        }
        let d = b.ty.lo;
        let edge = self.bin(Bin::Eq, a, k(i32::MIN), line)?;
        let clipped = self.bin(Bin::Max, a, k(-i32::MAX), line)?;
        let other = if d == i32::MIN {
            clipped
        } else {
            let below = self.bin(Bin::Min, clipped, k(0), line)?;
            let above = self.bin(Bin::Max, clipped, k(0), line)?;
            let left = self.residual(below, b, line)?;
            let right = self.residual(above, b, line)?;
            self.bin(Bin::Add, left, right, line)?
        };
        self.choose(edge, &Data::int(i32::MIN % d), &Data::One(other), line)?
            .scalar()
    }
}
