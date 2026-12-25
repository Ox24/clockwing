use super::*;

enum Key<'a> {
    Field(&'a str),
    Index(Atom),
}

impl Builder<'_> {
    // Each index is a literal even for a run-time slice. Capture both
    // endpoints once before the body, then charge the full static interval.
    // The Boolean attached to each item determines if that iteration runs.
    pub(super) fn items(
        &mut self,
        x: &Expr,
        end: Option<&Expr>,
        env: &Env,
        guard: Atom,
    ) -> Check<Vec<(Data, Atom)>> {
        let data = self.expr(x, env, guard)?;
        let Some(y) = end else {
            let Data::Array(xs) = data else {
                return Err("iteration expects an array or a bounded integer range".into());
            };
            return Ok(xs.into_iter().map(|x| (x, truth())).collect());
        };
        let start = data.scalar()?.integer()?;
        let stop = self.expr(y, env, guard)?.scalar()?.integer()?;
        let span = i64::from(stop.ty.hi) - i64::from(start.ty.lo);
        if !(1..=MAX_REPEAT as i64).contains(&span) {
            return Err(format!(
                "range needs 1 to 128 possible positions, found {} from {} to {} exclusive",
                span.max(0),
                start.ty.lo,
                stop.ty.hi
            ));
        }
        let mut items = Vec::with_capacity(span as usize);
        for i in start.ty.lo..stop.ty.hi {
            let at = Atom::literal(i, false);
            let above = if i >= start.ty.hi {
                truth()
            } else {
                self.bin(Bin::Le, start, at, x.line)?
            };
            let below = if i < stop.ty.lo {
                truth()
            } else {
                self.bin(Bin::Lt, at, stop, y.line)?
            };
            let active = self.conjunction(above, below, x.line)?;
            items.push((Data::One(at), active));
        }
        Ok(items)
    }

    pub(super) fn conjunction(&mut self, a: Atom, b: Atom, line: usize) -> Check<Atom> {
        if a == truth() {
            Ok(b)
        } else if b == truth() {
            Ok(a)
        } else {
            self.bin(Bin::And, a, b, line)
        }
    }

    fn updated(
        &mut self,
        old: &Data,
        keys: &[Key<'_>],
        op: Option<Update>,
        rhs: &Data,
        line: usize,
    ) -> Check<Data> {
        let Some((head, tail)) = keys.split_first() else {
            if let Some(update) = op {
                let (a, b) = (old.scalar()?, rhs.scalar()?);
                return Ok(Data::One(match update {
                    Update::Binary(bin) => self.bin(bin, a, b, line)?,
                    Update::Remainder => self.remainder(a, b, line)?,
                }));
            }
            if !old.is_like(rhs) {
                return Err("assignment changes the type or shape".into());
            }
            return Ok(rhs.clone());
        };
        match (head, old) {
            (Key::Field(k), Data::Record(name, fields)) => {
                let mut values = fields.clone();
                let (_, v) = values
                    .iter_mut()
                    .find(|(name, _)| name == k)
                    .ok_or_else(|| format!("unknown field '{k}'"))?;
                *v = self.updated(v, tail, op, rhs, line)?;
                let updated = Data::Record(name.clone(), values);
                self.module.types[name].accepts(&updated)?;
                Ok(updated)
            }
            (Key::Index(idx), Data::Array(xs)) => {
                self.bounds(*idx, xs.len())?;
                let mut result = xs.clone();
                if let Source::Const(k) = idx.source {
                    result[k as usize] = self.updated(&xs[k as usize], tail, op, rhs, line)?;
                } else {
                    for (i, item) in xs.iter().enumerate() {
                        let c = self.bin(Bin::Eq, *idx, Atom::literal(i as i32, false), line)?;
                        let new = self.updated(item, tail, op, rhs, line)?;
                        result[i] = self.choose(c, &new, item, line)?;
                    }
                }
                Ok(Data::Array(result))
            }
            _ => Err("assignment path does not match the value".into()),
        }
    }

    pub(super) fn block(
        &mut self,
        lines: &[Line],
        env: &mut Env,
        guard: Atom,
        may_return: bool,
    ) -> Check<Option<Data>> {
        self.blocks += 1;
        if self.blocks > 32 {
            return Err("nested blocks and continuations exceed 32 levels".into());
        }
        let initial = env.0.len();
        for (i, s) in lines.iter().enumerate() {
            self.spend()?;
            let result = self
                .statement(s, env, guard, may_return, &lines[i + 1..])
                .map_err(|why| located(s.line, why))?;
            if result.is_some() {
                env.0.truncate(initial);
                self.blocks -= 1;
                return Ok(result);
            }
        }
        env.0.truncate(initial);
        self.blocks -= 1;
        Ok(None)
    }
    fn join(&mut self, c: Atom, env: &mut Env, a: &Env, b: &Env, line: usize) -> Check<()> {
        for ((slot, x), y) in env.0.iter_mut().zip(&a.0).zip(&b.0) {
            if slot.writable {
                slot.value = self.choose(c, &x.value, &y.value, line)?;
            }
        }
        Ok(())
    }
    fn statement(
        &mut self,
        s: &Line,
        env: &mut Env,
        guard: Atom,
        may_return: bool,
        tail: &[Line],
    ) -> Check<Option<Data>> {
        let line = s.line;
        match &s.action {
            Action::Step(alias, ty, name, args, restart) => {
                let parent = self
                    .path
                    .as_deref()
                    .ok_or("stateful function requires an explicit step at its call site")?;
                if self.blocks != self.stack || guard != truth() {
                    return Err("step must execute exactly once before any early return".into());
                }
                let path = if parent.is_empty() {
                    alias.clone()
                } else {
                    format!("{parent}.{alias}")
                };
                let id = self.module.functions[..self.index]
                    .iter()
                    .position(|f| f.name == *name)
                    .ok_or_else(|| {
                        format!("unknown step function '{name}' — declare it before use")
                    })?;
                let mut values = vec![];
                let mut count = 0;
                for x in args {
                    let v = self.expr(x, env, guard)?;
                    count += v.size();
                    if count > MAX_AGGREGATE {
                        return Err("step exceeds 128 scalar arguments".into());
                    }
                    values.push(v);
                }
                let inherited = self.restart;
                if let Some(x) = restart {
                    // Evaluate this clause once, after the arguments and before
                    // entering the child, even if a parent has already restarted.
                    let active = self
                        .expr(x, env, guard)?
                        .scalar()?
                        .boolean()
                        .map_err(|why| x.error(format!("restart condition — {why}")))?;
                    self.restart = Some(match inherited {
                        None => active,
                        Some(parent) => self.bin(Bin::Or, parent, active, x.line)?,
                    });
                }
                let result = self.call(id, values, guard, line, Some(path));
                self.restart = inherited;
                let value = result.map_err(|why| format!("stepping '{name}' — {why}"))?;
                env.bind(alias, value.clone(), false, ty.as_ref())?;
                self.produced.push((alias.clone(), value));
            }
            Action::Bind(n, writable, ty, x) => {
                let value = self.expr(x, env, guard)?;
                env.bind(n, value, *writable, ty.as_ref())
                    .map_err(|why| x.error(why))?;
            }
            Action::Set(n, path, op, x) => {
                let mut keys = vec![];
                for m in path {
                    keys.push(match m {
                        Member::Field(f) => Key::Field(f),
                        Member::Index(i) => Key::Index(self.expr(i, env, guard)?.scalar()?),
                    })
                }
                let rhs = self.expr(x, env, guard)?;
                let slot = env
                    .0
                    .iter_mut()
                    .find(|b| b.name == *n)
                    .ok_or_else(|| format!("unknown local '{n}'"))?;
                if !slot.writable {
                    return Err(format!(
                        "'{n}' is immutable — declare a mutable local with 'var'"
                    ));
                }
                let value = self.updated(&slot.value, &keys, *op, &rhs, line)?;
                if let Some(t) = &slot.limit {
                    t.accepts(&value)
                        .map_err(|why| x.error(format!("assignment to '{n}' — {why}")))?
                }
                slot.value = value;
            }
            Action::Check(x) => {
                let c = self.expr(x, env, guard)?.scalar()?.boolean()?;
                self.obligation(c, guard, line, Op::Assert, "assertion".into())?;
                self.refine(env, x, true)?;
            }
            Action::For(k, x, end, body) => {
                let items = self.items(x, end.as_ref(), env, guard)?;
                for (v, selected) in items {
                    self.spend()?;
                    if selected == truth() {
                        env.bind(k, v, false, None)?;
                        self.block(body, env, guard, false)?;
                        env.0.pop();
                    } else {
                        let active = self.conjunction(guard, selected, line)?;
                        let before = env.clone();
                        let mut next = before.clone();
                        next.bind(k, v, false, None)?;
                        self.block(body, &mut next, active, false)?;
                        next.0.pop();
                        self.join(selected, env, &next, &before, line)?;
                    }
                }
            }
            Action::While(test, limit, body) => {
                // Inactive iterations preserve every mutable binding. Tests
                // are pure. A true final test is a failed proof obligation,
                // never a silent truncation to the requested bound.
                for _ in 0..*limit {
                    self.spend()?;
                    let c = self.expr(test, env, guard)?.scalar()?.boolean()?;
                    let active = if guard == truth() {
                        c
                    } else {
                        self.bin(Bin::And, guard, c, line)?
                    };
                    let old = env.clone();
                    let mut next = old.clone();
                    self.refine(&mut next, test, true)?;
                    self.block(body, &mut next, active, false)?;
                    self.join(c, env, &next, &old, line)?;
                }
                let more = self.expr(test, env, guard)?.scalar()?.boolean()?;
                let done = self.invert(more, line)?;
                self.obligation(
                    done,
                    guard,
                    line,
                    Op::Assert,
                    format!(
                        "loop still active after {limit} iteration{}",
                        if *limit == 1 { "" } else { "s" }
                    ),
                )?;
                self.refine(env, test, false)?;
            }
            Action::Jump(_) => return Err("unnormalized loop transfer".into()),
            Action::Return(x) => {
                if !may_return {
                    return Err("unnormalized return in a loop".into());
                }
                return Ok(Some(self.expr(x, env, guard)?));
            }
            Action::Unpack(key, k, yes, no) => {
                let Data::Optional(tag, payload) = self.expr(key, env, guard)? else {
                    return Err(key.error("some/none match requires an optional value".into()));
                };
                let (on, off) = self.conditions(guard, tag, line)?;
                let (mut some, mut none) = (env.clone(), env.clone());
                some.bind(k, *payload, false, None)?;
                self.block(yes, &mut some, on, false)?;
                some.0.pop();
                self.block(no, &mut none, off, false)?;
                self.join(tag, env, &some, &none, line)?;
            }
            Action::Match(key, arms) => {
                // Capture the subject once. Every arm starts with the
                // same incoming values. Only the matching arm contributes
                // effects. An exhaustive match needs no synthetic default.
                let value = self.expr(key, env, guard)?;
                let subject = value.discriminant()?;
                let mut accumulated = None;
                for (pattern, body) in arms {
                    let test = self.bin(Bin::Eq, subject, pattern.label, line)?;
                    let active = if guard == truth() {
                        test
                    } else {
                        self.bin(Bin::And, guard, test, line)?
                    };
                    let mut branch = env.clone();
                    branch.pattern(&value, pattern)?;
                    self.block(body, &mut branch, active, false)?;
                    if pattern.binder.is_some() {
                        branch.0.pop();
                    }
                    if let Some(prior) = accumulated {
                        let mut merged = env.clone();
                        self.join(test, &mut merged, &branch, &prior, line)?;
                        accumulated = Some(merged);
                    } else {
                        accumulated = Some(branch);
                    }
                }
                let selected = accumulated.ok_or("match needs an arm")?;
                // Never export a local narrowing of an immutable binding.
                for (base, final_slot) in env.0.iter_mut().zip(selected.0) {
                    if base.writable {
                        base.value = final_slot.value
                    }
                }
            }
            Action::If(test, yes, no) => {
                let c = self.expr(test, env, guard)?.scalar()?.boolean()?;
                let (on, off) = self.conditions(guard, c, line)?;
                let (mut a, mut b) = (env.clone(), env.clone());
                self.refine(&mut a, test, true)?;
                self.refine(&mut b, test, false)?;
                let mut left = self.block(yes, &mut a, on, may_return)?;
                let mut right = self.block(no, &mut b, off, may_return)?;
                // A return in exactly one arm makes the suffix run only
                // under the opposite predicate. Values are still total.
                if left.is_some() && right.is_none() {
                    right = self.block(tail, &mut b, off, may_return)?;
                } else if right.is_some() && left.is_none() {
                    left = self.block(tail, &mut a, on, may_return)?;
                } else if left.is_some() && !tail.is_empty() {
                    return Err("unreachable statements after a returning conditional".into());
                }
                self.join(c, env, &a, &b, line)?;
                match (left, right) {
                    (Some(x), Some(y)) => return Ok(Some(self.choose(c, &x, &y, line)?)),
                    (None, None) => (),
                    _ => {
                        return Err(
                            "conditional must return on both paths or continue on both paths"
                                .into(),
                        )
                    }
                }
            }
        }
        Ok(None)
    }
}
