//! Intersect the interval of a local integer with a selected comparison.
//! These are path-local copies. An inactive branch must still be total,
//! so represent the narrower interval explicitly in the instruction list.
use super::*;

fn reverse(k: Bin) -> Bin {
    match k {
        Bin::Lt => Bin::Gt,
        Bin::Le => Bin::Ge,
        Bin::Gt => Bin::Lt,
        Bin::Ge => Bin::Le,
        x => x,
    }
}
fn opposite(k: Bin) -> Bin {
    match k {
        Bin::Lt => Bin::Ge,
        Bin::Le => Bin::Gt,
        Bin::Gt => Bin::Le,
        Bin::Ge => Bin::Lt,
        Bin::Ne => Bin::Eq,
        Bin::Eq => Bin::Ne,
        x => x,
    }
}
fn range(k: Bin, lo: i32, hi: i32, v: i32) -> (i64, i64) {
    // Includes empty intersections at MIN-1 and MAX+1.
    let (a, b, x) = (i64::from(lo), i64::from(hi), i64::from(v));
    match k {
        Bin::Lt => (a, b.min(x - 1)),
        Bin::Le => (a, b.min(x)),
        Bin::Gt => (a.max(x + 1), b),
        Bin::Ge => (a.max(x), b),
        Bin::Eq => (a.max(x), b.min(x)),
        Bin::Ne => (a + i64::from(a == x), b - i64::from(b == x)),
        _ => (a, b),
    }
}

impl Builder<'_> {
    fn known(&self, env: &Env, expr: &Expr) -> Option<i32> {
        let read = |n: &str| env.get(n).or_else(|| self.module.constant(n, self.index));
        let data = match &expr.node {
            Node::Const(x) => x,
            Node::Name(n) => read(n)?,
            Node::Call(n, args) if n == "len" => {
                let [Expr {
                    node: Node::Name(key),
                    ..
                }] = args.as_slice()
                else {
                    return None;
                };
                let Data::Array(xs) = read(key)? else {
                    return None;
                };
                return Some(xs.len() as i32);
            }
            _ => return None,
        };
        data.scalar().ok()?.integer().ok()?.number().ok()
    }

    fn comparison<'e>(
        &self,
        env: &Env,
        op: Bin,
        a: &'e Expr,
        b: &'e Expr,
    ) -> Option<(&'e str, Bin, i32)> {
        if let Node::Name(n) = &a.node {
            if let Some(v) = self.known(env, b) {
                return Some((n, op, v));
            }
        }
        let Node::Name(n) = &b.node else { return None };
        Some((n, reverse(op), self.known(env, a)?))
    }

    pub(super) fn refine(&mut self, env: &mut Env, test: &Expr, yes: bool) -> Check<()> {
        let (name, k, v) = match &test.node {
            Node::Not(x) => return self.refine(env, x, !yes),
            Node::Binary(op, x, y) if (*op == Bin::And && yes) || (*op == Bin::Or && !yes) => {
                self.refine(env, x, yes)?;
                return self.refine(env, y, yes);
            }
            Node::Binary(op, x, y) => {
                let Some(t) = self.comparison(env, *op, x, y) else {
                    return Ok(());
                };
                t
            }
            _ => return Ok(()),
        };
        let Some(slot) = env.0.iter_mut().find(|t| t.name == name) else {
            return Ok(());
        };
        let Data::One(a) = &mut slot.value else {
            return Ok(());
        };
        if a.ty.bit || a.tag.is_some() {
            return Ok(());
        }
        let (lo, hi) = (a.ty.lo, a.ty.hi);
        let (l, h) = range(if yes { k } else { opposite(k) }, lo, hi, v);
        if l > h || (l == i64::from(lo) && h == i64::from(hi)) {
            return Ok(());
        }
        let (l, h) = (l as i32, h as i32);
        if l == h {
            *a = Atom::literal(l, false);
        } else {
            if l > lo {
                *a = self.bin(Bin::Max, *a, Atom::literal(l, false), test.line)?
            }
            if h < hi {
                *a = self.bin(Bin::Min, *a, Atom::literal(h, false), test.line)?
            }
        }
        Ok(())
    }
}
