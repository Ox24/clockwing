//! Direct, untimed semantics for the structured language. Execute only
//! selected branches, carry source values and implement transfers with
//! ordinary returns. This reader shares the grammar and static checks,
//! but never calls the register builder, kernel or control normalizer.
//! The comparison boundary is one function call, including persistent state.
use super::*;
use std::fmt::Write;

mod expressions;
mod statements;
mod value;
use value::Value;

enum Halt {
    Fault(Fault),
    Invalid(String),
}

impl From<&str> for Halt {
    fn from(why: &str) -> Self {
        Self::Invalid(why.into())
    }
}
impl From<String> for Halt {
    fn from(why: String) -> Self {
        Self::Invalid(why)
    }
}
type Eval<T> = Result<T, Halt>;
type Store = BTreeMap<String, Value>;

#[derive(Default)]
struct Log {
    frames: Option<bool>,
    map: crate::project::SourceMap,
    text: String,
}

impl Log {
    fn event(
        &mut self,
        line: usize,
        level: usize,
        event: &str,
        value: std::fmt::Arguments<'_>,
    ) -> Eval<()> {
        let Some(frames) = self.frames else {
            return Ok(());
        };
        if frames {
            writeln!(self.text, "{line}\t{level}\t{event}\t{value}").unwrap();
        } else {
            let line = self.map.get(line).map_or_else(
                || format!("{line:>4}"),
                |(name, local)| format!("{name}:{local}"),
            );
            writeln!(
                self.text,
                "{line}   {}{event:<10} {value}",
                "  ".repeat(level)
            )
            .unwrap();
        }
        if self.text.len() > (1 << 20) {
            return Err("trace exceeds 1 MiB. Use fewer calls or trace a smaller function".into());
        }
        Ok(())
    }
}

#[derive(Default, Clone)]
struct Locals(Vec<(String, Value)>);
impl Locals {
    fn push(&mut self, name: &str, v: Value) {
        self.0.push((name.into(), v));
    }
    fn lookup(&self, name: &str) -> Option<Value> {
        self.0
            .iter()
            .rev()
            .find(|(k, _)| k == name)
            .map(|(_, x)| x.clone())
    }
    fn at(&mut self, name: &str) -> Eval<&mut Value> {
        self.0
            .iter_mut()
            .rev()
            .find(|(k, _)| k == name)
            .map(|(_, v)| v)
            .ok_or("missing local".into())
    }
}

enum Index {
    At(usize),
    Key(String),
}
enum Transfer {
    Run,
    Return(Value),
    Break,
    Continue,
}

struct Run<'src, 'a> {
    module: &'src Module,
    definition: usize,
    state: &'a mut Store,
    log: &'a mut Log,
    layout: Vec<(String, &'src Type)>,
    path: String,
    restart: bool,
    depth: usize,
}

impl<'src> Run<'src, '_> {
    fn event(&mut self, line: usize, kind: &str, value: std::fmt::Arguments<'_>) -> Eval<()> {
        self.log.event(line, self.depth, kind, value)
    }

    fn call(&mut self, name: &str, args: Vec<Value>, alias: Option<&str>) -> Eval<Value> {
        let (definition, f) = self
            .module
            .functions
            .iter()
            .enumerate()
            .find(|(_, f)| f.name == name)
            .ok_or("unknown function")?;
        if self.depth >= MAX_FRAMES {
            return Err("call depth exceeded".into());
        }
        let base = self.path.len();
        if let Some(alias) = alias {
            self.path.push_str(alias);
            self.path.push('.');
        }
        self.event(f.line, "call", format_args!("{name}"))?;
        self.depth += 1;
        let caller = std::mem::replace(&mut self.definition, definition);
        let result = self.invoke(f, args);
        self.definition = caller;
        self.depth -= 1;
        self.path.truncate(base);
        result
    }

    fn require(&mut self, tests: &[Expr], vars: &mut Locals, pre: bool) -> Eval<()> {
        for x in tests {
            let yes = self.expression(x, vars)?.truth()?;
            self.event(
                x.line,
                if pre { "requires" } else { "ensures" },
                format_args!("{yes}"),
            )?;
            if !yes {
                return Err(Halt::Fault(if self.depth > 1 {
                    Fault::Assertion
                } else if pre {
                    Fault::Precondition
                } else {
                    Fault::Postcondition
                }));
            }
        }
        Ok(())
    }

    // Each owner checks its own state, including in a nested step. The
    // output predicate observes updated source variables directly, before
    // they can replace the caller's store. Do not consult the lowered IR.
    fn invariant(&mut self, f: &Function, env: &Locals, entering: bool) -> Eval<()> {
        if f.invariants.is_empty() {
            return Ok(());
        }
        let mut cells = Locals::default();
        if let Some((key, n)) = &f.size {
            cells.push(key, Value::Int(*n as i32));
        }
        for (key, _, _, _) in &f.cells {
            cells.push(key, env.lookup(key).ok_or("missing state")?);
        }
        for x in &f.invariants {
            let yes = self.expression(x, &mut cells)?.truth()?;
            self.event(
                x.line,
                if entering { "invariant" } else { "preserve" },
                format_args!("{yes}"),
            )?;
            if !yes {
                return Err(Halt::Fault(if entering {
                    Fault::Precondition
                } else {
                    Fault::Postcondition
                }));
            }
        }
        Ok(())
    }

    fn invoke(&mut self, f: &'src Function, args: Vec<Value>) -> Eval<Value> {
        let mut env = Locals::default();
        if let Some((key, n)) = &f.size {
            self.event(f.line, "size", format_args!("{key} = {n}"))?;
            env.push(key, Value::Int(*n as i32));
        }
        for ((key, _), v) in f.params.iter().zip(args) {
            self.event(f.line, "argument", format_args!("{key} = {v}"))?;
            env.push(key, v);
        }
        for (key, t, seed, line) in &f.cells {
            let path = format!("{}{key}", self.path);
            let v = if let Some(value) = self.state.get(&path) {
                value.clone()
            } else {
                Value::literal(self.module, seed)?
            };
            self.event(*line, "state", format_args!("{path} = {v}"))?;
            self.layout.push((path, t));
            env.push(key, v);
        }
        self.invariant(f, &env, true)?;
        if self.restart {
            for (key, _, seed, line) in &f.cells {
                let v = Value::literal(self.module, seed)?;
                let path = format!("{}{key}", self.path);
                self.event(*line, "restart", format_args!("{path} = {v}"))?;
                *env.at(key)? = v;
            }
        }
        self.require(&f.requires, &mut env, true)?;
        let mut checks = env.clone();
        let Transfer::Return(answer) = self.block(&f.code, &mut env, &mut checks)? else {
            return Err("body did not return".into());
        };
        self.invariant(f, &env, false)?;
        for (key, _, _, line) in &f.cells {
            let v = env.lookup(key).ok_or("missing state")?;
            let path = format!("{}{key}", self.path);
            self.event(*line, "stage", format_args!("{path} = {v}"))?;
            checks.push(&format!("after.{key}"), v.clone());
            self.state.insert(path, v);
        }
        checks.push("result", answer.clone());
        self.require(&f.ensures, &mut checks, false)?;
        Ok(answer)
    }
}

/// One interpreter instance per group of calls. Checked source calls are
/// the only entry point. The kernel result never chooses a source path.
pub(super) struct Session {
    module: Module,
    states: BTreeMap<String, Store>,
    log: Log,
}

impl Session {
    pub(super) fn new(src: &str, frames: Option<bool>) -> Check<Self> {
        Ok(Self {
            module: parse::source(src)?,
            states: BTreeMap::new(),
            log: Log {
                frames,
                ..Log::default()
            },
        })
    }
    pub(super) fn with_files(&mut self, map: crate::project::SourceMap) {
        self.log.map = map;
    }
    pub(super) fn reset(&mut self) {
        self.states.clear();
    }
    pub(super) fn text(self) -> String {
        self.log.text.trim_end().to_owned()
    }

    pub(super) fn compare(
        &mut self,
        name: &str,
        args: &[Data],
        machine: (&Program, &Machine),
        fault: Fault,
        result: &[i32],
    ) -> Check<()> {
        let (p, m) = machine;
        let state = self.states.entry(name.to_owned()).or_default();
        let mut run = Run {
            module: &self.module,
            definition: 0,
            state,
            log: &mut self.log,
            layout: vec![],
            path: String::new(),
            restart: false,
            depth: 0,
        };
        match run.compare(name, args, p, m, fault, result) {
            Ok(()) => Ok(()),
            Err(Halt::Invalid(why)) => Err(format!("source check of '{name}' — {why}")),
            Err(Halt::Fault(f)) => Err(format!("unexpected source fault {f:?} in '{name}'")),
        }
    }
}

impl Run<'_, '_> {
    fn compare(
        &mut self,
        name: &str,
        args: &[Data],
        p: &Program,
        m: &Machine,
        fault: Fault,
        result: &[i32],
    ) -> Eval<()> {
        let f = self
            .module
            .functions
            .iter()
            .find(|f| f.name == name)
            .ok_or("unknown function")?;
        let values = args
            .iter()
            .map(|x| Value::literal(self.module, x))
            .collect::<Eval<_>>()?;
        match self.call(name, values, None) {
            Ok(answer) => {
                if fault != Fault::Ok {
                    return Err(format!(
                        "source returned {answer}, register machine reported {fault:?}"
                    )
                    .into());
                }
                let mut words = result.iter().copied();
                let produced = Value::read(&f.output, &mut words)?;
                if answer != produced || words.next().is_some() {
                    return Err(format!(
                        "source returned {answer}, register machine returned {produced}"
                    )
                    .into());
                }
                let mut fields = m.state().iter().take(p.states.len()).copied();
                for (path, t) in &self.layout {
                    let actual = Value::read(t, &mut fields)?;
                    if self.state.get(path) != Some(&actual) {
                        return Err(format!("persistent value disagrees at {path}").into());
                    }
                }
                if fields.next().is_some() {
                    return Err("unexpected persistent fields".into());
                }
                self.event(f.line, "commit", format_args!("{name} = {answer}"))?;
            }
            Err(Halt::Fault(source_fault)) => {
                self.state.clear();
                if source_fault != fault || *m.state() != p.initial {
                    return Err(format!("source reset on {source_fault:?}, machine reported {fault:?} or retained state").into());
                }
                self.event(f.line, "reset", format_args!("{name} · {fault:?}"))?;
            }
            Err(e) => return Err(e),
        }
        Ok(())
    }
}
