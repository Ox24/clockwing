use super::*;

impl Builder<'_> {
    pub(super) fn bin(&mut self, op: Bin, x: Atom, y: Atom, line: usize) -> Check<Atom> {
        if x.tag != y.tag || x.tag.is_some() && !matches!(op, Bin::Eq | Bin::Ne) {
            return Err("enum values only support equality within the same declaration".into());
        }
        let ty = x.ty.binary(op, y.ty).map_err(|why| {
            if op == Bin::Div && (why.contains("zero") || why.contains("overflow")) {
                format!("{why} — use checked_div for a result that may be absent")
            } else {
                why
            }
        })?;
        if let (Source::Const(l), Source::Const(r)) = (x.source, y.source) {
            return Ok(Atom::literal(
                op.apply(l, r).ok_or("invalid constant arithmetic")?,
                ty.bit,
            ));
        }
        let a = self.slot(x, line)?;
        let b = self.slot(y, line)?;
        self.emit(Op::Binary(op, a, b), ty, line)
    }
    // Compare values in declaration order. An absent optional has no
    // observable payload. Still charge both sides and every component.
    fn equal(&mut self, a: &Data, b: &Data, line: usize) -> Check<Atom> {
        let fields = match (a, b) {
            (Data::One(x), Data::One(y)) => return self.bin(Bin::Eq, *x, *y, line),
            (Data::Variant(tag, xs), Data::Variant(other, ys)) if tag.tag == other.tag => {
                let mut ok = self.bin(Bin::Eq, *tag, *other, line)?;
                for ((i, x), (_, y)) in xs.iter().zip(ys) {
                    // Inactive cases have fixed storage but are unobservable.
                    let same = self.equal(x, y, line)?;
                    let label = Atom {
                        tag: tag.tag,
                        ..Atom::literal(*i as i32, false)
                    };
                    let inactive = self.bin(Bin::Ne, *tag, label, line)?;
                    let holds = self.bin(Bin::Or, inactive, same, line)?;
                    ok = self.bin(Bin::And, ok, holds, line)?;
                }
                return Ok(ok);
            }
            (Data::Optional(tag, x), Data::Optional(other, y)) => {
                let tags = self.bin(Bin::Eq, *tag, *other, line)?;
                let payload = self.equal(x, y, line)?;
                let absent = self.invert(*tag, line)?;
                let ok = self.bin(Bin::Or, absent, payload, line)?;
                return self.bin(Bin::And, tags, ok, line);
            }
            (Data::Array(xs), Data::Array(ys)) if xs.len() == ys.len() => {
                xs.iter().zip(ys).collect::<Vec<_>>()
            }
            (Data::Record(t, xs), Data::Record(u, ys)) if t == u && xs.len() == ys.len() => xs
                .iter()
                .zip(ys)
                .map(|((_, x), (_, y))| (x, y))
                .collect::<Vec<_>>(),
            _ => return Err("equality requires the same type and shape".into()),
        };
        let mut acc = None;
        for (x, y) in fields {
            let item = self.equal(x, y, line)?;
            acc = Some(if let Some(prev) = acc {
                self.bin(Bin::And, prev, item, line)?
            } else {
                item
            });
        }
        acc.ok_or("empty comparison".into())
    }
    pub(super) fn invert(&mut self, x: Atom, line: usize) -> Check<Atom> {
        x.boolean()?;
        match x.source {
            Source::Const(v) => Ok(Atom::literal(1 - v, true)),
            Source::Reg(i, _) => self.emit(Op::Not(i), BOOL, line),
        }
    }
    pub(super) fn conditions(
        &mut self,
        guard: Atom,
        pred: Atom,
        line: usize,
    ) -> Check<(Atom, Atom)> {
        pred.boolean()?;
        let no = self.invert(pred, line)?;
        if guard == truth() {
            return Ok((pred, no));
        }
        Ok((
            self.bin(Bin::And, guard, pred, line)?,
            self.bin(Bin::And, guard, no, line)?,
        ))
    }
    pub(super) fn choose(&mut self, c: Atom, a: &Data, b: &Data, line: usize) -> Check<Data> {
        c.boolean()?;
        if !a.is_like(b) {
            return Err("different types on conditional paths".into());
        }
        if a == b || c.source == Source::Const(1) {
            return Ok(a.clone());
        }
        if c.source == Source::Const(0) {
            return Ok(b.clone());
        }
        match (a, b) {
            (Data::One(x), Data::One(y)) => {
                let ty = Ty {
                    bit: x.ty.bit,
                    lo: x.ty.lo.min(y.ty.lo),
                    hi: x.ty.hi.max(y.ty.hi),
                };
                let pred = self.slot(c, line)?;
                let yes = self.slot(*x, line)?;
                let no = self.slot(*y, line)?;
                Ok(Data::One(Atom {
                    tag: x.tag,
                    ..self.emit(Op::Select(pred, yes, no), ty, line)?
                }))
            }
            (Data::Variant(x, a), Data::Variant(y, b)) => {
                let tag = self
                    .choose(c, &Data::One(*x), &Data::One(*y), line)?
                    .scalar()?;
                let fields = a
                    .iter()
                    .zip(b)
                    .map(|((n, v), (_, w))| Ok((*n, self.choose(c, v, w, line)?)))
                    .collect::<Check<_>>()?;
                Ok(Data::Variant(tag, fields))
            }
            (Data::Optional(x, v), Data::Optional(y, w)) => {
                let tag = self
                    .choose(c, &Data::One(*x), &Data::One(*y), line)?
                    .scalar()?;
                let payload = self.choose(c, v, w, line)?;
                Data::optional(tag, payload)
            }
            (Data::Array(a), Data::Array(b)) => Ok(Data::Array(
                a.iter()
                    .zip(b)
                    .map(|(x, y)| self.choose(c, x, y, line))
                    .collect::<Check<_>>()?,
            )),
            (Data::Record(n, a), Data::Record(_, b)) => {
                let fields = a
                    .iter()
                    .zip(b)
                    .map(|((name, x), (_, y))| Ok((name.clone(), self.choose(c, x, y, line)?)))
                    .collect::<Check<_>>()?;
                Ok(Data::Record(n.clone(), fields))
            }
            _ => Err("incompatible branches".into()),
        }
    }
    pub(super) fn bounds(&self, idx: Atom, n: usize) -> Check<()> {
        if idx.integer()?.ty.lo < 0 || idx.ty.hi >= n as i32 {
            Err(format!(
                "index range [{}..={}] escapes array of length {n} — guard the index or use get(array, index) for an optional read",
                idx.ty.lo, idx.ty.hi
            ))
        } else {
            Ok(())
        }
    }
    fn indexed(&mut self, data: Data, idx: Atom, line: usize) -> Check<Data> {
        let Data::Array(xs) = data else {
            return Err("indexing requires an array".into());
        };
        self.bounds(idx, xs.len())?;
        if let Source::Const(i) = idx.source {
            return Ok(xs[i as usize].clone());
        }
        let mut v = xs[0].clone();
        for (i, x) in xs.into_iter().enumerate().skip(1) {
            let test = self.bin(Bin::Eq, idx, Atom::literal(i as i32, false), line)?;
            v = self.choose(test, &x, &v, line)?;
        }
        Ok(v)
    }
    fn get(&mut self, xs: &Data, i: Atom, line: usize) -> Check<Data> {
        let Data::Array(items) = xs else {
            return Err("get expects an array and an integer".into());
        };
        let lower = self.bin(Bin::Max, i, Atom::literal(0, false), line)?;
        let safe = self.bin(
            Bin::Min,
            lower,
            Atom::literal((items.len() - 1) as i32, false),
            line,
        )?;
        let valid = self.bin(Bin::Eq, i, safe, line)?;
        let x = self.indexed(xs.clone(), safe, line)?;
        let payload = self.choose(valid, &x, &x.neutral(), line)?;
        Data::optional(valid, payload)
    }

    /// Keep every evaluated division defined, including an inactive one.
    /// Split off -1 so i32::MIN / -1 cannot reach the guest.
    fn checked_div(&mut self, x: Atom, y: Atom, line: usize) -> Check<Data> {
        let k = |n| Atom::literal(n, false);
        let nonzero = self.bin(Bin::Ne, y, k(0), line)?;
        let least = self.bin(Bin::Eq, x, k(i32::MIN), line)?;
        let neg_one = self.bin(Bin::Eq, y, k(-1), line)?;
        let overflow = self.bin(Bin::And, least, neg_one, line)?;
        let safe = self.invert(overflow, line)?;
        let valid = self.bin(Bin::And, nonzero, safe, line)?;
        let pos = self.bin(Bin::Max, y, k(1), line)?;
        let neg = self.bin(Bin::Min, y, k(-2), line)?;
        let up = Data::One(self.bin(Bin::Div, x, pos, line)?);
        let down = Data::One(self.bin(Bin::Div, x, neg, line)?);
        let bounded = self.bin(Bin::Max, x, k(-i32::MAX), line)?;
        let opposite = Data::One(self.bin(Bin::Sub, k(0), bounded, line)?);
        let minus = self.bin(Bin::Lt, y, k(0), line)?;
        let both = self.choose(minus, &down, &up, line)?;
        let quotient = self.choose(neg_one, &opposite, &both, line)?;
        let payload = self.choose(valid, &quotient, &Data::int(0), line)?;
        Data::optional(valid, payload)
    }

    pub(super) fn expr(&mut self, x: &Expr, env: &Env, guard: Atom) -> Check<Data> {
        self.spend()?;
        self.level += 1;
        if self.level > 64 {
            return Err("nested expressions across calls exceed 64 levels".into());
        }
        let v = self.term(x, env, guard).map_err(|why| x.error(why));
        self.level -= 1;
        v
    }
    fn term(&mut self, x: &Expr, env: &Env, guard: Atom) -> Check<Data> {
        let line = x.line;
        let v = match &x.node {
            Node::Const(v) => v.clone(),
            Node::Inject(e, n, x) => e.construct(*n, Some(self.expr(x, env, guard)?))?,
            Node::Name(n) => env
                .get(n)
                .or_else(|| self.module.constant(n, self.index))
                .cloned()
                .ok_or_else(|| {
                    if self.module.constant_at.contains_key(n) {
                        format!("constant '{n}' is declared later — move it before this function")
                    } else {
                        format!("unknown value '{n}'")
                    }
                })?,
            Node::Array(xs) => {
                let mut out = vec![];
                let mut count = 0;
                for child in xs {
                    let val = self.expr(child, env, guard)?;
                    count += val.size();
                    if count > MAX_AGGREGATE {
                        return Err("array exceeds 128 scalar fields".into());
                    }
                    out.push(val)
                }
                Data::array(out)?
            }
            Node::Repeat(item, n) => self.expr(item, env, guard)?.repeat(*n)?,
            Node::Record(name, fields) => {
                let mut pairs = vec![];
                let mut count = 0;
                for (k, e) in fields {
                    let val = self.expr(e, env, guard)?;
                    count += val.size();
                    if count > MAX_AGGREGATE {
                        return Err("record exceeds 128 scalar fields".into());
                    }
                    pairs.push((k.clone(), val));
                }
                Data::record(&self.module.types[name], pairs)?
            }
            Node::Access(obj, member) => {
                let a = self.expr(obj, env, guard)?;
                match member.as_ref() {
                    Member::Field(f) => a.field(f)?.clone(),
                    Member::Index(i) => {
                        let idx = self.expr(i, env, guard)?.scalar()?;
                        self.indexed(a, idx, line)?
                    }
                }
            }
            Node::Neg(a) => {
                let value = self.expr(a, env, guard)?.scalar()?.integer()?;
                Data::One(self.bin(Bin::Sub, Atom::literal(0, false), value, line)?)
            }
            Node::Not(a) => {
                let value = self.expr(a, env, guard)?.scalar()?;
                Data::One(self.invert(value, line)?)
            }
            Node::Remainder(a, b) => {
                let x = self.expr(a, env, guard)?.scalar()?;
                let y = self.expr(b, env, guard)?.scalar()?;
                Data::One(self.remainder(x, y, line)?)
            }
            Node::Binary(op @ (Bin::And | Bin::Or), a, b) => {
                let left = self.expr(a, env, guard)?.scalar()?.boolean()?;
                let when = *op == Bin::And;
                let run = if b.has_call() {
                    let path = if when { left } else { self.invert(left, line)? };
                    if guard == truth() {
                        path
                    } else {
                        self.bin(Bin::And, guard, path, line)?
                    }
                } else {
                    guard
                };
                let mut rhs = env.clone();
                self.refine(&mut rhs, a, when)?;
                let right = self.expr(b, &rhs, run)?.scalar()?.boolean()?;
                Data::One(self.bin(*op, left, right, line)?)
            }
            Node::Binary(op @ (Bin::Eq | Bin::Ne), a, b) => {
                let left = self.expr(a, env, guard)?;
                let right = self.expr(b, env, guard)?;
                Data::One(match (&left, &right) {
                    (Data::One(x), Data::One(y)) => self.bin(*op, *x, *y, line)?,
                    _ => {
                        let eq = self.equal(&left, &right, line)?;
                        if *op == Bin::Ne {
                            self.invert(eq, line)?
                        } else {
                            eq
                        }
                    }
                })
            }
            Node::Binary(op, a, b) => {
                let left = self.expr(a, env, guard)?.scalar()?;
                let right = self.expr(b, env, guard)?.scalar()?;
                Data::One(self.bin(*op, left, right, line)?)
            }
            Node::Fold(f) => {
                let items = self.items(&f.start, f.end.as_ref(), env, guard)?;
                // Check the seed even when every position is skipped. Check
                // each update before the mask merges it with the old value.
                let mut acc = self.expr(&f.seed, env, guard)?;
                f.ty.accepts(&acc)
                    .map_err(|why| f.seed.error(format!("fold seed for '{}' — {why}", f.name)))?;
                let mut scope = env.clone();
                for (v, selected) in items {
                    self.spend()?;
                    scope.bind(&f.item, v, false, None)?;
                    scope.bind(&f.name, acc.clone(), false, None)?;
                    let active = self.conjunction(guard, selected, line)?;
                    let update = self.expr(&f.body, &scope, active)?;
                    f.ty.accepts(&update).map_err(|why| {
                        f.body
                            .error(format!("fold update for '{}' — {why}", f.name))
                    })?;
                    scope.0.truncate(env.0.len());
                    acc = self.choose(selected, &update, &acc, line)?;
                }
                acc
            }
            Node::Map(k, x, end, body) => {
                let items = self.items(x, end.as_deref(), env, guard)?;
                // One value in every position. A possibly absent iteration
                // has no neutral element from which to build an array.
                if items.iter().any(|(_, mask)| *mask != truth()) {
                    return Err("map needs a fixed number of elements — use an array or fixed range, or use for to update a prefix".into());
                }
                let mut scope = env.clone();
                let mut values = Vec::with_capacity(items.len());
                for (v, _) in items {
                    self.spend()?;
                    scope.bind(k, v, false, None)?;
                    values.push(self.expr(body, &scope, guard)?);
                    scope.0.pop();
                }
                Data::array(values)?
            }
            Node::Reduce(op, k, x, end, body) => {
                let items = self.items(x, end.as_deref(), env, guard)?;
                let mut scope = env.clone();
                let mut acc = None;
                // Evaluate all selected terms. An inactive position
                // contributes the identity and imposes no call obligation.
                for (v, selected) in items {
                    self.spend()?;
                    scope.bind(k, v, false, None)?;
                    let active = self.conjunction(guard, selected, line)?;
                    let value = self.expr(body, &scope, active)?.scalar()?;
                    let term = if *op == Bin::Add {
                        value.integer()?
                    } else {
                        value.boolean()?
                    };
                    let neutral = Atom::literal(i32::from(*op == Bin::And), *op != Bin::Add);
                    let checked = self
                        .choose(selected, &Data::One(term), &Data::One(neutral), line)?
                        .scalar()?;
                    scope.0.pop();
                    acc = Some(if let Some(prev) = acc {
                        self.bin(*op, prev, checked, line)?
                    } else {
                        checked
                    });
                }
                Data::One(acc.ok_or("empty reduction")?)
            }
            Node::Unpack(x, n, yes, no) => {
                let Data::Optional(tag, value) = self.expr(x, env, guard)? else {
                    return Err("some/none match requires an optional value".into());
                };
                let (on, off) = self.conditions(guard, tag, line)?;
                let mut scope = env.clone();
                scope.bind(n, *value, false, None)?;
                let left = self.expr(yes, &scope, on)?;
                let right = self.expr(no, env, off)?;
                self.choose(tag, &left, &right, line)?
            }
            Node::Match(key, arms) => {
                let value = self.expr(key, env, guard)?;
                let subject = value.discriminant()?;
                let mut values = Vec::with_capacity(arms.len());
                for (pattern, expr) in arms {
                    let test = self.bin(Bin::Eq, subject, pattern.label, line)?;
                    let active = if guard == truth() {
                        test
                    } else {
                        self.bin(Bin::And, guard, test, line)?
                    };
                    let mut scope = env.clone();
                    scope.pattern(&value, pattern)?;
                    values.push((test, self.expr(expr, &scope, active)?));
                }
                let (_, mut result) = values.pop().ok_or("match needs an arm")?;
                for (test, item) in values.into_iter().rev() {
                    result = self.choose(test, &item, &result, line)?;
                }
                result
            }
            Node::Choice(c, a, b) => {
                let test = self.expr(c, env, guard)?.scalar()?.boolean()?;
                let (yes, no) = self.conditions(guard, test, line)?;
                let mut scope = env.clone();
                self.refine(&mut scope, c, true)?;
                let left = self.expr(a, &scope, yes)?;
                let mut scope = env.clone();
                self.refine(&mut scope, c, false)?;
                let right = self.expr(b, &scope, no)?;
                self.choose(test, &left, &right, line)?
            }
            Node::Call(n, args) if n == "result" => {
                let [Expr {
                    node: Node::Name(key),
                    ..
                }] = args.as_slice()
                else {
                    return Err("result requires the name of a step".into());
                };
                env.get(&format!("result.{key}"))
                    .cloned()
                    .ok_or("result(name) is only available for a direct step in a postcondition")?
            }
            Node::Call(n, args) if n == "after" => {
                let [Expr {
                    node: Node::Name(key),
                    ..
                }] = args.as_slice()
                else {
                    return Err("after needs a state name".into());
                };
                env.get(&format!("after.{key}"))
                    .cloned()
                    .ok_or("after requires a state cell in a postcondition")?
            }
            Node::Call(name, args) => {
                let mut values = vec![];
                let mut count = 0;
                for arg in args {
                    let val = self.expr(arg, env, guard)?;
                    count += val.size();
                    if count > MAX_AGGREGATE {
                        return Err("call exceeds 128 scalar arguments".into());
                    }
                    values.push(val);
                }
                match (name.as_str(), values.as_slice()) {
                    ("min" | "max", [a, b]) => {
                        let op = if name == "min" { Bin::Min } else { Bin::Max };
                        Data::One(self.bin(op, a.scalar()?, b.scalar()?, line)?)
                    }
                    ("len", [Data::Array(xs)]) => Data::int(xs.len() as i32),
                    ("some", [x]) => Data::optional(truth(), x.clone())?,
                    ("get", [xs, i]) => self.get(xs, i.scalar()?.integer()?, line)?,
                    ("checked_div", [x, y]) => {
                        self.checked_div(x.scalar()?.integer()?, y.scalar()?.integer()?, line)?
                    }
                    ("clamp", [x, a, b]) => {
                        let (lo, hi) = (a.scalar()?.integer()?, b.scalar()?.integer()?);
                        if lo.ty.hi > hi.ty.lo {
                            return Err("clamp bounds can be reversed".into());
                        }
                        let bottom = self.bin(Bin::Max, x.scalar()?, lo, line)?;
                        Data::One(self.bin(Bin::Min, bottom, hi, line)?)
                    }
                    ("abs", [x]) => {
                        let a = x.scalar()?.integer()?;
                        let z = Atom::literal(0, false);
                        let neg = self.bin(Bin::Sub, z, a, line)?;
                        let max = self.bin(Bin::Max, a, neg, line)?;
                        Data::One(self.bin(Bin::Max, z, max, line)?)
                    }
                    (
                        "min" | "max" | "clamp" | "len" | "abs" | "get" | "some" | "checked_div",
                        _,
                    ) => return Err(format!("invalid arguments to '{name}'")),
                    _ => {
                        let id=self.module.functions[..self.index].iter().position(|f|f.name==*name)
                            .ok_or_else(||format!("unknown function '{name}' — declare it before use, recursion is forbidden"))?;
                        self.call(id, values, guard, line, None)
                            .map_err(|why| format!("calling '{name}' — {why}"))?
                    }
                }
            }
        };
        Ok(v)
    }
}
