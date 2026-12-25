use super::*;

impl Run<'_, '_> {
    pub(super) fn iterable(
        &mut self,
        x: &Expr,
        end: Option<&Expr>,
        env: &mut Locals,
    ) -> Eval<Vec<Value>> {
        let start = self.expression(x, env)?;
        if let Some(y) = end {
            let from = start.int()?;
            let to = self.expression(y, env)?.int()?;
            if i64::from(to) - i64::from(from) > MAX_REPEAT as i64 {
                return Err("invalid iteration range".into());
            }
            Ok((from..to).map(Value::Int).collect())
        } else {
            start.sequence()
        }
    }

    pub(super) fn index(&mut self, key: &Member, env: &mut Locals) -> Eval<Index> {
        Ok(match key {
            Member::Index(x) => Index::At(self.expression(x, env)?.int()? as usize),
            Member::Field(k) => Index::Key(k.clone()),
        })
    }

    pub(super) fn arguments(&mut self, xs: &[Expr], env: &mut Locals) -> Eval<Vec<Value>> {
        xs.iter()
            .map(|x| self.expression(x, env))
            .collect::<Eval<_>>()
    }

    fn builtin_or_call(&mut self, name: &str, xs: Vec<Value>) -> Eval<Value> {
        use Value::{Array, Int};
        Ok(match (name, xs.as_slice()) {
            ("min", [Int(x), Int(y)]) => Int((*x).min(*y)),
            ("max", [Int(x), Int(y)]) => Int((*x).max(*y)),
            ("clamp", [Int(x), Int(a), Int(b)]) if a <= b => Int((*x).clamp(*a, *b)),
            ("abs", [Int(x)]) => Value::narrow(i64::from(*x).abs())?,
            ("len", [Array(vs)]) => Int(vs.len() as i32),
            ("some", [x]) => Value::Some(Box::new(x.clone())),
            ("get", [Array(vs), Int(i)]) => match vs.get(*i as usize) {
                Some(x) => Value::Some(Box::new(x.clone())),
                None => Value::None,
            },
            ("checked_div", [Int(x), Int(y)]) => match x.checked_div(*y) {
                Some(z) => Value::Some(Box::new(Int(z))),
                None => Value::None,
            },
            _ => self.call(name, xs, None)?,
        })
    }

    pub(super) fn expression(&mut self, expr: &Expr, env: &mut Locals) -> Eval<Value> {
        use Node::*;
        let line = expr.line;
        Ok(match &expr.node {
            Const(d) => Value::literal(self.module, d)?,
            Inject(e, n, x) => Value::inject(
                Value::atom(self.module, e.case(*n))?,
                self.expression(x, env)?,
            )?,
            Name(n) => {
                if let Some(v) = env.lookup(n) {
                    v
                } else {
                    Value::literal(
                        self.module,
                        self.module
                            .constant(n, self.definition)
                            .ok_or("unknown identifier")?,
                    )?
                }
            }
            Record(n, items) => {
                let Some(Type::Record(decl, schema)) = self.module.types.get(n) else {
                    return Err("missing structure type".into());
                };
                let mut fields = Store::new();
                for (key, x) in items {
                    fields.insert(key.clone(), self.expression(x, env)?);
                }
                let mut sorted = Vec::new();
                for (k, _) in schema {
                    sorted.push((k.clone(), fields.remove(k).ok_or("missing field")?));
                }
                Value::Record(decl.clone(), sorted)
            }
            Array(xs) => Value::Array(self.arguments(xs, env)?),
            Repeat(x, n) => Value::Array(vec![self.expression(x, env)?; *n]),
            Access(x, k) => {
                let mut v = self.expression(x, env)?;
                v.select(&self.index(k, env)?)?.clone()
            }
            Neg(x) => Value::narrow(-i64::from(self.expression(x, env)?.int()?))?,
            Not(x) => Value::Bool(!self.expression(x, env)?.truth()?),
            Binary(op, x, y) => {
                let lhs = self.expression(x, env)?;
                match (op, &lhs) {
                    (Bin::And, Value::Bool(false)) | (Bin::Or, Value::Bool(true)) => lhs,
                    _ => lhs.calc(Update::Binary(*op), &self.expression(y, env)?)?,
                }
            }
            Remainder(x, y) => {
                let lhs = self.expression(x, env)?;
                lhs.calc(Update::Remainder, &self.expression(y, env)?)?
            }
            Choice(c, yes, no) => {
                let active = self.expression(c, env)?.truth()?;
                self.event(line, "if", format_args!("{active}"))?;
                self.expression(if active { yes } else { no }, env)?
            }
            Match(x, arms) => {
                let key = self.expression(x, env)?;
                self.event(line, "match", format_args!("{key}"))?;
                for (pattern, y) in arms {
                    if key.bind_pattern(self.module, pattern, env)? {
                        let answer = self.expression(y, env);
                        if pattern.binder.is_some() {
                            env.0.pop();
                        }
                        return answer;
                    }
                }
                return Err("no matching variant".into());
            }
            Unpack(x, k, yes, no) => {
                let v = self.expression(x, env)?;
                self.event(line, "match", format_args!("{v}"))?;
                match v {
                    Value::Some(payload) => {
                        env.push(k, *payload);
                        let answer = self.expression(yes, env)?;
                        env.0.pop();
                        answer
                    }
                    Value::None => self.expression(no, env)?,
                    _ => return Err("expected optional subject".into()),
                }
            }
            Fold(f) => {
                let items = self.iterable(&f.start, f.end.as_ref(), env)?;
                let mut acc = self.expression(&f.seed, env)?;
                self.event(line, "fold", format_args!("{} = {acc} (seed)", f.name))?;
                for item in items {
                    env.push(&f.item, item);
                    env.push(&f.name, acc);
                    acc = self.expression(&f.body, env)?;
                    env.0.pop();
                    env.0.pop();
                    self.event(line, "fold", format_args!("{} = {acc}", f.name))?;
                }
                acc
            }
            Map(k, x, end, term) => {
                let items = self.iterable(x, end.as_deref(), env)?;
                let mut values = Vec::with_capacity(items.len());
                for item in items {
                    env.push(k, item);
                    let value = self.expression(term, env)?;
                    env.0.pop();
                    self.event(line, "map", format_args!("[{}] = {value}", values.len()))?;
                    values.push(value);
                }
                Value::Array(values)
            }
            Reduce(op, k, x, end, term) => {
                let mut answer = match op {
                    Bin::Add => Value::Int(0),
                    Bin::And => Value::Bool(true),
                    Bin::Or => Value::Bool(false),
                    _ => return Err("invalid reduction".into()),
                };
                for v in self.iterable(x, end.as_deref(), env)? {
                    env.push(k, v);
                    // Every item is evaluated, even after any/all is decided.
                    let next = self.expression(term, env)?;
                    env.0.pop();
                    answer = answer.calc(Update::Binary(*op), &next)?;
                }
                self.event(line, "reduce", format_args!("{answer}"))?;
                answer
            }
            Call(n, args) if n == "result" || n == "after" => {
                let [Expr { node: Name(k), .. }] = args.as_slice() else {
                    return Err("expected an instance or state name".into());
                };
                env.lookup(&format!("{n}.{k}"))
                    .ok_or("unknown postcondition reference")?
            }
            Call(n, args) => {
                let xs = self.arguments(args, env)?;
                self.builtin_or_call(n, xs)?
            }
        })
    }
}
