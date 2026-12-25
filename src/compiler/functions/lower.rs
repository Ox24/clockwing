//! Value-based lowering. Both arms are total, pure computations. Predicates
//! guard assertions and a join selects each live result. Arrays and records
//! disappear before code generation.
use super::*;

mod expression;
mod path;
mod remainder;
mod sharing;
mod statements;

#[derive(Clone)]
struct Binding {
    name: String,
    writable: bool,
    limit: Option<Type>,
    value: Data,
}

#[derive(Clone, Default)]
struct Env(Vec<Binding>);

impl Env {
    fn bind(&mut self, name: &str, value: Data, writable: bool, limit: Option<&Type>) -> Check<()> {
        if self.0.len() >= 256 {
            return Err("more than 256 local bindings".into());
        }
        if self.0.iter().any(|b| b.name == name) {
            return Err(format!("duplicate binding '{name}'"));
        }
        if let Some(t) = limit {
            t.accepts(&value)
                .map_err(|why| format!("binding '{name}' — {why}"))?
        }
        self.0.push(Binding {
            name: name.to_owned(),
            writable,
            limit: limit.cloned(),
            value,
        });
        Ok(())
    }
    fn pattern(&mut self, value: &Data, pattern: &Pattern) -> Check<()> {
        if let Some(key) = &pattern.binder {
            self.bind(key, value.argument(pattern.label)?, false, None)?;
        }
        Ok(())
    }

    fn get(&self, name: &str) -> Option<&Data> {
        self.0.iter().find(|b| b.name == name).map(|b| &b.value)
    }
}

struct Builder<'m> {
    module: &'m Module,
    numbering: sharing::Numbering,
    p: Program,
    index: usize,
    steps: usize,
    stack: usize,
    current: usize,
    level: usize,
    blocks: usize,
    // Return values made available to the direct caller's postconditions.
    produced: Vec<(String, Data)>,
    // Only the current function can create or reuse these slots. Type
    // and enum checks precede this step. The IR stores integer words.
    literals: BTreeMap<i32, u8>,
    // None is a pure call. An empty path denotes the outermost instance.
    path: Option<String>,
    // The active restart condition applies throughout one instance tree.
    restart: Option<Atom>,
}

fn located(line: usize, why: String) -> String {
    Location::default().annotate(line, why)
}
fn port(ty: Ty, at: &mut usize) -> Check<Port> {
    let start = *at;
    *at += if ty.bit { 1 } else { 4 };
    if *at > 128 {
        return Err("argument or result exceeds 128 bytes".into());
    }
    Ok(Port {
        low: ty.lo,
        high: ty.hi,
        bit: ty.bit,
        at: start as u8,
    })
}
fn truth() -> Atom {
    Atom::literal(1, true)
}

impl Builder<'_> {
    fn spend(&mut self) -> Check<()> {
        self.steps += 1;
        if self.steps > MAX_STEPS {
            Err("function expansion exceeded 8,192 steps".into())
        } else {
            Ok(())
        }
    }
    fn emit(&mut self, op: Op, ty: Ty, line: usize) -> Check<Atom> {
        let pc = self.p.code.len();
        let occurrence = pc + self.p.reused;
        if occurrence >= 1024 {
            return Err(format!(
                "line {line} — expansion exceeds 1,024 operations before sharing"
            ));
        }
        if let Some(id) = self.numbering.lookup(op, pc) {
            self.p.reused += 1;
            self.p.occurrences.push(crate::compiler::Occurrence {
                slot: id,
                line,
                call: self.current,
            });
            return Ok(Atom {
                ty,
                source: Source::Reg(id, occurrence),
                tag: None,
            });
        }
        let id = self
            .p
            .code
            .len()
            .try_into()
            .map_err(|_| format!("line {line} — expanded program exceeds 256 instructions"))?;
        self.p.code.push(op);
        self.p.lines.push(line);
        self.p.occurrences.push(crate::compiler::Occurrence {
            slot: id,
            line,
            call: self.current,
        });
        Ok(Atom {
            ty,
            source: Source::Reg(id, occurrence),
            tag: None,
        })
    }
    fn slot(&mut self, a: Atom, line: usize) -> Check<u8> {
        match a.source {
            Source::Reg(i, _) => Ok(i),
            Source::Const(k) => {
                if let Some(&i) = self.literals.get(&k) {
                    self.p.shared_literals += 1;
                    return Ok(i);
                }
                let Source::Reg(i, _) = self.emit(Op::Const(k), a.ty, line)?.source else {
                    return Err("emitted literal has no register".into());
                };
                self.literals.insert(k, i);
                Ok(i)
            }
        }
    }
    fn compile(&mut self, entry: &Entry) -> Check<()> {
        let (index, f) = self
            .module
            .functions
            .iter()
            .enumerate()
            .find(|(_, f)| f.name == entry.name)
            .ok_or_else(|| format!("line {} — unknown entry '{}'", entry.line, entry.name))?;
        f.output
            .accepts(&entry.fallback)
            .map_err(|why| format!("line {} — invalid fallback — {why}", entry.line))?;
        self.p.name = f.name.clone();
        self.p.period = entry.separation;
        self.p.release = entry.release;
        self.p.deadline = entry.deadline;
        self.p.fresh = entry.fresh;
        let mut offset = 0;
        let mut args = vec![];
        for (name, t) in &f.params {
            let value = t.instantiate(name, &mut |key, ty| {
                let q = port(ty, &mut offset)?;
                self.p.inputs.push((key.to_owned(), q));
                self.emit(Op::Input(q), ty, f.line)
            })?;
            args.push(value);
        }
        let mut offset = 0;
        let mut fallback = entry.fallback.atoms().into_iter();
        f.output.instantiate("result", &mut |key, ty| {
            let q = port(ty, &mut offset)?;
            self.p.outputs.push((key.to_owned(), q));
            let x = fallback.next().ok_or("missing fallback")?;
            q.write(&mut self.p.fallback, x.number()?);
            Ok(x)
        })?;
        self.call(index, args, truth(), f.line, Some(String::new()))
            .map_err(|why| located(f.line, why))?;
        self.check_initial_invariants()?;
        if let Some(depth) = f.history {
            horizon::check(&self.p, depth, f.line)?;
        }
        Ok(())
    }
    // Check an inlined callee under its declared argument ranges. E.g.
    // calling a guarded quotient with a literal zero must not make its
    // unselected nonzero arm ill-typed through constant specialization.
    fn parameter(&mut self, ty: &Type, arg: Data, line: usize) -> Check<Data> {
        ty.accepts(&arg)?;
        let mut leaves = arg.atoms().into_iter();
        ty.instantiate("", &mut |_, ty| {
            let x = leaves.next().ok_or("missing argument component")?;
            if x.ty == ty {
                return Ok(x);
            }
            match x.source {
                Source::Const(v) => self.emit(Op::Const(v), ty, line),
                Source::Reg(..) => Ok(Atom { ty, ..x }),
            }
        })
    }

    fn state(&mut self, f: &Function, env: &mut Env) -> Check<()> {
        for (name, ty, init, line) in &f.cells {
            let mut initial = init.atoms().into_iter();
            let current = ty.instantiate(name, &mut |key, ty| {
                let k = self.p.states.len();
                if k >= STATES {
                    return Err("persistent state exceeds 16 scalar cells".into());
                }
                let label = match self.path.as_deref() {
                    None | Some("") => key.to_owned(),
                    Some(prefix) => format!("{prefix}.{key}"),
                };
                self.p.states.push(label);
                self.p.state_ranges.push((ty.lo, ty.hi));
                self.p.initial[k] = initial.next().ok_or("missing initial value")?.number()?;
                self.emit(Op::Old(k as u8), ty, *line)
            })?;
            env.bind(name, current, true, Some(ty))?;
        }
        Ok(())
    }
    fn stage(
        &mut self,
        f: &Function,
        after: &Env,
        checks: &mut Env,
        mut old_index: usize,
        line: usize,
    ) -> Check<()> {
        for (name, ty, _, _) in &f.cells {
            let mut items = after
                .get(name)
                .ok_or("lost a state binding")?
                .atoms()
                .into_iter();
            let staged = ty.instantiate(name, &mut |_, ty| {
                let a = items.next().ok_or("missing next-state value")?;
                let reg = self.slot(a, line)?;
                let k = old_index;
                old_index += 1;
                self.emit(Op::Next(k as u8, reg), ty, line)
            })?;
            staged.record_writers(&mut self.p, &mut Vec::new())?;
            checks.bind(&format!("after.{name}"), staged, false, None)?;
        }
        Ok(())
    }
    fn publish(&mut self, f: &Function, value: &Data, line: usize) -> Check<Data> {
        let mut items = value.atoms().into_iter().enumerate();
        let published = f.output.instantiate("result", &mut |_, ty| {
            let (j, a) = items.next().ok_or("missing return value")?;
            let reg = self.slot(a, line)?;
            self.emit(Op::Write(self.p.outputs[j].1, reg), ty, line)
        })?;
        published.record_writers(&mut self.p, &mut Vec::new())?;
        Ok(published)
    }
    // A clause observes one owner's state at two boundaries. Rebuild the
    // scope so parameters, other instances, return values and temporary
    // path refinements cannot enter either copy of the predicate.
    fn invariant_checks(&mut self, f: &Function, env: &Env, post: bool) -> Check<Vec<usize>> {
        if f.invariants.is_empty() {
            return Ok(vec![]);
        }
        let mut cells = Env::default();
        if let Some((key, n)) = &f.size {
            cells.bind(key, Data::int(*n as i32), false, None)?;
        }
        for (name, _, _, _) in &f.cells {
            let from = if post {
                format!("after.{name}")
            } else {
                name.clone()
            };
            let data = env.get(&from).ok_or("lost a state binding")?;
            cells.bind(name, data.clone(), false, None)?;
        }
        let mut marks = vec![];
        for x in &f.invariants {
            let before = self.p.functions.len();
            let claim = self
                .expr(x, &cells, truth())
                .and_then(|v| v.scalar()?.boolean())
                .map_err(|why| x.error(format!("state invariant in {} — {why}", f.name)))?;
            if self.p.functions.len() != before {
                return Err(x.error("state invariants cannot call user functions".to_owned()));
            }
            let point = if post { "before commit" } else { "on entry" };
            self.obligation(
                claim,
                truth(),
                x.line,
                if post { Op::Ensure } else { Op::Require },
                format!("state invariant {point} in {}", f.name),
            )?;
            marks.push(self.p.code.len() - 1);
        }
        Ok(marks)
    }

    /// Reject a false initial predicate even in check-only and browser
    /// builds. Unknown inputs and results never provide evidence for a
    /// state predicate. Lean independently checks the seed and induction.
    fn check_initial_invariants(&self) -> Check<()> {
        if self.p.invariants.is_empty() {
            return Ok(());
        }
        let mut regs = [None; 256];
        for (pc, op) in self.p.code.iter().enumerate() {
            let reg = |i: u8| regs[usize::from(i)];
            regs[pc] = (|| match *op {
                Op::Old(k) => Some(self.p.initial[usize::from(k)]),
                Op::Const(v) => Some(v),
                Op::Not(i) => Some(1 - reg(i)?),
                Op::Binary(b, i, j) => b.apply(reg(i)?, reg(j)?),
                Op::Select(c, i, j) => reg(if reg(c)? == 1 { i } else { j }),
                _ => None,
            })();
        }
        for &(pc, _) in &self.p.invariants {
            let Op::Require(i) = self.p.code[pc] else {
                return Err("missing invariant check".into());
            };
            if regs[usize::from(i)] != Some(1) {
                return Err(located(
                    self.p.lines[pc],
                    format!("initial state violates {}", self.p.checks[&pc]),
                ));
            }
        }
        Ok(())
    }

    fn call(
        &mut self,
        index: usize,
        args: Vec<Data>,
        guard: Atom,
        line: usize,
        path: Option<String>,
    ) -> Check<Data> {
        if self.stack >= MAX_FRAMES || self.p.functions.len() >= 128 {
            return Err("expansion exceeds 12 nested calls or 128 total calls".into());
        }
        let f = &self.module.functions[index];
        if path.is_none() && !f.cells.is_empty() {
            return Err(format!(
                "'{}' owns state — use 'let name = step {}(...);'",
                f.name, f.name
            ));
        }
        let root = path.as_deref() == Some("");
        let start = if root { 0 } else { self.p.code.len() };
        let base = self.p.states.len();
        let instance = path.as_ref().filter(|n| !n.is_empty()).map(|name| {
            self.p.instances.push(crate::Instance {
                path: name.clone(),
                block: f.name.clone(),
                line,
                slots: start..start,
                cells: base..base,
                inputs: vec![],
                outputs: vec![],
            });
            self.p.instances.len() - 1
        });
        let owner = path.is_some().then_some(self.p.functions.len());
        let prior = self.numbering.enter(owner, index, f.shared, guard, &args);
        let caller = std::mem::replace(&mut self.path, if f.shared { None } else { path });
        let pool = std::mem::take(&mut self.literals);
        let record = self.p.functions.len();
        let parent = std::mem::replace(&mut self.current, record);
        self.p.functions.push(FunctionCost {
            name: f.name.clone(),
            line,
            start,
            end: start,
            budget: f.budget,
            history: f.history,
        });
        let previous = self.index;
        self.index = index;
        self.stack += 1;
        let mut scope = Env::default();
        if let Some((key, n)) = &f.size {
            scope.bind(key, Data::int(*n as i32), false, None)?;
        }
        if args.len() != f.params.len() {
            return Err(format!("'{}' expects {} arguments", f.name, f.params.len()));
        }
        for ((key, ty), val) in f.params.iter().zip(args) {
            let value = self
                .parameter(ty, val, line)
                .map_err(|why| format!("argument '{key}' — {why}"))?;
            scope.bind(key, value, false, Some(ty))?;
        }
        if self.path.is_some() {
            self.state(f, &mut scope)?
        }
        // The inductive predicate describes *stored* cells at the boundary.
        // Preconditions, the body and postconditions all see the chosen start.
        let entering = self.invariant_checks(f, &scope, false)?;
        if let Some(flag) = self.restart {
            for (key, _, seed, at) in &f.cells {
                let binding = scope
                    .0
                    .iter_mut()
                    .find(|b| &b.name == key)
                    .ok_or("lost a restart binding")?;
                binding.value = self.choose(flag, seed, &binding.value, *at)?;
            }
        }
        for x in &f.requires {
            let claim = self.expr(x, &scope, guard)?.scalar()?.boolean()?;
            self.obligation(
                claim,
                guard,
                x.line,
                if root { Op::Require } else { Op::Assert },
                format!("precondition of {}", f.name),
            )?;
        }
        for x in f.invariants.iter().chain(&f.requires) {
            self.refine(&mut scope, x, true)?;
        }
        let mut checks = scope.clone();
        let mark = self.produced.len();
        let data = self
            .block(&f.code, &mut scope, guard, true)?
            .ok_or_else(|| format!("function '{}' needs a return on every path", f.name))?;
        let at = f.code.last().map_or(f.line, |s| s.line);
        f.output.accepts(&data).map_err(|why| {
            let why = format!("return from '{}' — {why}", f.name);
            // After a join the type belongs to several possible returns.
            // Point to the function unless there is just one final return.
            match f.code.as_slice() {
                [before @ .., Line {
                    action: Action::Return(x),
                    ..
                }] if !before.iter().any(|s| matches!(s.action, Action::If(..))) => x.error(why),
                _ => located(f.line, why),
            }
        })?;
        if self.path.is_some() {
            self.stage(f, &scope, &mut checks, base, at)?;
        }
        let leaving = self.invariant_checks(f, &checks, true)?;
        self.p.invariants.extend(entering.into_iter().zip(leaving));
        let result = if root {
            self.publish(f, &data, at)?
        } else {
            data
        };
        for (alias, x) in self.produced.drain(mark..) {
            checks.bind(&format!("result.{alias}"), x, false, None)?;
        }
        checks.bind("result", result.clone(), false, None)?;
        for x in &f.ensures {
            let claim = self.expr(x, &checks, guard)?.scalar()?.boolean()?;
            self.obligation(
                claim,
                guard,
                x.line,
                if root { Op::Ensure } else { Op::Assert },
                format!("postcondition of {}", f.name),
            )?;
        }
        let end = self.p.code.len();
        self.p.functions[record].end = end;
        if let Some(cap) = f.budget {
            if end - start > cap {
                return Err(format!(
                    "line {} — '{}' uses {} operations, over its budget of {cap}",
                    f.line,
                    f.name,
                    end - start
                ));
            }
        }
        if let Some(i) = instance {
            if base == self.p.states.len() {
                return Err(format!("'{}' has no state — use an ordinary call", f.name));
            }
            self.p.instances[i].slots.end = end;
            self.p.instances[i].cells.end = self.p.states.len();
        }
        self.literals = pool;
        self.path = caller;
        self.numbering.context = prior;
        self.stack -= 1;
        self.current = parent;
        self.index = previous;
        Ok(result)
    }
    fn obligation(
        &mut self,
        claim: Atom,
        guard: Atom,
        line: usize,
        op: fn(u8) -> Op,
        note: String,
    ) -> Check<()> {
        let check = match guard.source {
            Source::Const(1) => claim,
            Source::Const(_) => truth(),
            _ => {
                let inactive = self.invert(guard, line)?;
                self.bin(Bin::Or, inactive, claim, line)?
            }
        };
        let reg = self.slot(check, line)?;
        self.p.checks.insert(self.p.code.len(), note);
        self.emit(op(reg), BOOL, line)?;
        Ok(())
    }
}

pub(super) fn expand(module: &Module, entry: &Entry) -> Check<Program> {
    let mut b = Builder {
        module,
        numbering: sharing::Numbering::default(),
        p: empty().p,
        index: 0,
        steps: 0,
        stack: 0,
        current: 0,
        level: 0,
        blocks: 0,
        produced: Vec::new(),
        literals: BTreeMap::new(),
        path: None,
        restart: None,
    };
    b.compile(entry)?;
    Ok(b.p)
}

pub fn compile(src: &str) -> Check<Program> {
    let module = parse::program(src)?;
    let entry=module.entry.as_ref().ok_or(
        "this is a function library — use 'clockwing eval' to call a function or add an entry with a deadline and fallback")?;
    expand(&module, entry)
}
