use super::*;

impl Run<'_, '_> {
    pub(super) fn block(
        &mut self,
        code: &[Line],
        env: &mut Locals,
        checks: &mut Locals,
    ) -> Eval<Transfer> {
        let mark = env.0.len();
        let mut transfer = Transfer::Run;
        for stmt in code {
            transfer = self.statement(stmt, env, checks)?;
            if !matches!(transfer, Transfer::Run) {
                break;
            }
        }
        env.0.truncate(mark);
        Ok(transfer)
    }
    fn statement(&mut self, s: &Line, env: &mut Locals, checks: &mut Locals) -> Eval<Transfer> {
        let line = s.line;
        use Action::*;
        match &s.action {
            Jump(stop) => {
                self.event(
                    line,
                    if *stop { "break" } else { "continue" },
                    format_args!(""),
                )?;
                return Ok(if *stop {
                    Transfer::Break
                } else {
                    Transfer::Continue
                });
            }
            Return(x) => {
                let value = self.expression(x, env)?;
                self.event(line, "return", format_args!("{value}"))?;
                return Ok(Transfer::Return(value));
            }
            Check(x) => {
                let valid = self.expression(x, env)?.truth()?;
                self.event(line, "assert", format_args!("{valid}"))?;
                if !valid {
                    return Err(Halt::Fault(Fault::Assertion));
                }
            }
            Bind(n, var, _, x) => {
                let v = self.expression(x, env)?;
                self.event(
                    line,
                    if *var { "var" } else { "let" },
                    format_args!("{n} = {v}"),
                )?;
                env.push(n, v);
            }
            Step(alias, _, callee, args, restart) => {
                let values = self.arguments(args, env)?;
                let inherited = self.restart;
                if let Some(x) = restart {
                    let active = self.expression(x, env)?.truth()?;
                    self.restart = inherited || active;
                }
                let result = self.call(callee, values, Some(alias));
                self.restart = inherited;
                let v = result?;
                self.event(line, "step", format_args!("{alias} = {v}"))?;
                checks.push(&format!("result.{alias}"), v.clone());
                env.push(alias, v);
            }
            Set(n, path, op, x) => {
                let keys = path
                    .iter()
                    .map(|k| self.index(k, env))
                    .collect::<Eval<Vec<_>>>()?;
                let rhs = self.expression(x, env)?;
                let root = env.at(n)?;
                let mut target = &mut *root;
                for k in keys {
                    target = target.select(&k)?;
                }
                *target = match op {
                    Some(op) => target.calc(*op, &rhs)?,
                    None => rhs,
                };
                self.event(line, "assign", format_args!("{n} = {root}"))?;
            }
            Match(x, arms) => {
                let key = self.expression(x, env)?;
                self.event(line, "match", format_args!("{key}"))?;
                for (pattern, body) in arms {
                    if key.bind_pattern(self.module, pattern, env)? {
                        let transfer = self.block(body, env, checks);
                        if pattern.binder.is_some() {
                            env.0.pop();
                        }
                        return transfer;
                    }
                }
                return Err("no matching variant".into());
            }
            Unpack(x, k, yes, no) => {
                let key = self.expression(x, env)?;
                self.event(line, "match", format_args!("{key}"))?;
                match key {
                    Value::Some(payload) => {
                        env.push(k, *payload);
                        let transfer = self.block(yes, env, checks);
                        env.0.pop();
                        return transfer;
                    }
                    Value::None => return self.block(no, env, checks),
                    _ => return Err("expected optional subject".into()),
                }
            }
            If(c, yes, no) => {
                let active = self.expression(c, env)?.truth()?;
                self.event(line, "if", format_args!("{active}"))?;
                return self.block(if active { yes } else { no }, env, checks);
            }
            For(k, x, end, body) => {
                // Keep the original iteration sequence even if the body
                // changes the binding from which that sequence was read.
                for v in self.iterable(x, end.as_ref(), env)? {
                    self.event(line, "for", format_args!("{k} = {v}"))?;
                    env.push(k, v);
                    let transfer = self.block(body, env, checks)?;
                    env.0.pop();
                    match transfer {
                        Transfer::Run | Transfer::Continue => (),
                        Transfer::Break => break,
                        Transfer::Return(_) => return Ok(transfer),
                    }
                }
            }
            While(c, limit, body) => {
                for i in 0..=*limit {
                    let active = self.expression(c, env)?.truth()?;
                    self.event(
                        line,
                        "while",
                        format_args!("{active} · {i} of {limit} iterations used"),
                    )?;
                    if !active {
                        break;
                    }
                    if i == *limit {
                        self.event(line, "limit", format_args!("condition still true"))?;
                        return Err(Halt::Fault(Fault::Assertion));
                    }
                    match self.block(body, env, checks)? {
                        Transfer::Run | Transfer::Continue => (),
                        Transfer::Break => break,
                        exit @ Transfer::Return(_) => return Ok(exit),
                    }
                }
            }
        }
        Ok(Transfer::Run)
    }
}
