//! Compile-time integer expressions. No user code runs while a type or
//! budget is being read. Every arithmetic step checks its own range.
use super::*;

fn combine(op: Option<Bin>, a: i32, b: i32) -> Check<i32> {
    match op {
        Some(Bin::Div) | None if b == 0 => {
            Err("division or remainder by zero in a constant expression".into())
        }
        // Widen for MIN % -1. Its mathematical result is representable.
        None => Ok((i64::from(a) % i64::from(b)) as i32),
        Some(f @ (Bin::Add | Bin::Sub | Bin::Mul | Bin::Div)) => f
            .apply(a, b)
            .ok_or_else(|| "signed 32-bit overflow in a constant expression".into()),
        _ => Err("expected constant integer arithmetic".into()),
    }
}

impl Reader<'_> {
    // Decimal digits and a preceding minus form a single signed literal.
    // This lets -2147483648 through without accepting 2147483648 as i32.
    pub(super) fn signed_literal(&mut self) -> Check<i32> {
        let neg = self.eat("-");
        let v = i64::from(
            self.take()?
                .parse::<u32>()
                .map_err(|_| "expected unsigned 32-bit digits")?,
        );
        i32::try_from(if neg { -v } else { v })
            .map_err(|_| "literal outside signed 32-bit range".into())
    }

    fn width(&self, key: &str) -> Check<i32> {
        if let Some(Data::Array(xs)) = self.module.constants.get(key) {
            Ok(xs.len() as i32)
        } else {
            Err(format!(
                "compile-time len needs an earlier array constant, found '{key}'"
            ))
        }
    }

    fn number(&self, name: &str) -> Check<i32> {
        let error = || format!("'{name}' must be an earlier integer constant or a size parameter");
        self.module
            .constants
            .get(name)
            .and_then(|v| v.scalar().ok())
            .and_then(|v| v.integer().ok())
            .and_then(|v| v.number().ok())
            .ok_or_else(error)
    }

    fn factor(&mut self, depth: usize) -> Check<i32> {
        if depth > MAX_DEPTH {
            return Err("constant nesting exceeds 32".into());
        }
        let site = self.focus();
        let digit = |index: usize| {
            self.words
                .get(index)
                .is_some_and(|t| t.word.as_bytes()[0].is_ascii_digit())
        };
        if digit(self.index) || (self.peek() == "-" && digit(self.index + 1)) {
            return self.signed_literal().map_err(|why| site.annotate(1, why));
        }
        if self.eat("-") {
            return combine(Some(Bin::Sub), 0, self.factor(depth + 1)?)
                .map_err(|why| site.annotate(1, why));
        }
        if self.eat("(") {
            let v = self.sum(depth + 1)?;
            self.want(")")?;
            return Ok(v);
        }
        if self.eat("len") {
            self.want("(")?;
            let id = self.name()?;
            self.want(")")?;
            return self.width(&id).map_err(|why| site.annotate(1, why));
        }
        let id = self.name()?;
        self.number(&id).map_err(|why| site.annotate(1, why))
    }

    fn product(&mut self, depth: usize) -> Check<i32> {
        let mut acc = self.factor(depth)?;
        for _ in 0..MAX_DEPTH {
            let f = match self.peek() {
                "*" => Some(Bin::Mul),
                "/" => Some(Bin::Div),
                "%" => None,
                _ => return Ok(acc),
            };
            let site = self.focus();
            self.take()?;
            acc = combine(f, acc, self.factor(depth)?).map_err(|why| site.annotate(1, why))?;
        }
        Ok(acc)
    }
    fn sum(&mut self, depth: usize) -> Check<i32> {
        let mut acc = self.product(depth)?;
        for _ in 0..MAX_DEPTH {
            let f = match self.peek() {
                "+" => Bin::Add,
                "-" => Bin::Sub,
                _ => return Ok(acc),
            };
            let site = self.focus();
            self.take()?;
            acc =
                combine(Some(f), acc, self.product(depth)?).map_err(|why| site.annotate(1, why))?;
        }
        Ok(acc)
    }

    pub(super) fn signed(&mut self) -> Check<i32> {
        self.sum(0)
    }
    pub(super) fn nat(&mut self) -> Check<u32> {
        let site = self.focus();
        // Keep the full u32 range for an unadorned duration or operation
        // budget. The signed arithmetic rules apply to compound terms.
        if self
            .peek()
            .as_bytes()
            .first()
            .is_some_and(u8::is_ascii_digit)
            && !self
                .words
                .get(self.index + 1)
                .is_some_and(|t| matches!(t.word, "+" | "-" | "*" | "/" | "%"))
        {
            return self
                .take()?
                .parse()
                .map_err(|_| site.annotate(1, "expected an unsigned 32-bit count".into()));
        }
        self.signed()?
            .try_into()
            .map_err(|_| site.annotate(1, "expected a nonnegative constant expression".into()))
    }

    // Only the ordinary expression reader may reach this function.
    // Use the same checked operations for initializers at any depth.
    pub(super) fn arithmetic(&self, x: &Expr) -> Check<i32> {
        let value = match &x.node {
            Node::Const(v) => v.scalar()?.integer()?.number(),
            Node::Name(n) => self.number(n),
            Node::Neg(v) => combine(Some(Bin::Sub), 0, self.arithmetic(v)?),
            Node::Binary(op, l, r) => combine(Some(*op), self.arithmetic(l)?, self.arithmetic(r)?),
            Node::Remainder(l, r) => combine(None, self.arithmetic(l)?, self.arithmetic(r)?),
            Node::Call(n, vs) if n == "len" && vs.len() == 1 => {
                if let Node::Name(id) = &vs[0].node {
                    self.width(id)
                } else {
                    Err("compile-time len needs an earlier array constant".into())
                }
            }
            _ => Err(
                "expected a constant expression made of integers, sizes or array lengths".into(),
            ),
        };
        value.map_err(|why| x.error(why))
    }

    // A subscript is a size argument only when followed by an argument
    // list. Static sizes cannot contain a second array access.
    pub(super) fn qualified(&self) -> bool {
        if self.peek() != "[" {
            return false;
        }
        for (i, t) in self.words.iter().enumerate().skip(self.index + 1) {
            match t.word {
                "]" => return self.words.get(i + 1).is_some_and(|t| t.word == "("),
                "[" | ";" | "{" | "}" => return false,
                _ => {}
            }
        }
        false
    }
}
