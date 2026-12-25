use crate::{core::*, Check};
use std::collections::{BTreeMap, BTreeSet};
mod functions;
mod instances;
#[cfg(not(target_arch = "wasm32"))]
pub(crate) use functions::definitions;
pub use functions::{
    append_tests, check_definitions, compare_return, evaluate, failing_test, format_source,
    inspect, simulate, test_program, trace_calls, FailingTest, FunctionCost, Release, Simulation,
};
pub(crate) use functions::{
    inspect_source, interface, reproduce, scoped, trace_source, ParsedLibrary,
};
mod temporal;
pub use instances::Instance;
use instances::{Definitions, Destination, Interface};
pub(crate) use temporal::{Block, Kind};

/// Metadata for the static expansion. Kept in the compiler only.
#[derive(Debug)]
pub(crate) struct Occurrence {
    pub slot: u8,
    pub line: usize,
    pub call: usize,
}

#[derive(Debug)]
pub struct Program {
    pub name: String,
    pub period: u32,
    pub release: Release,
    pub functions: Vec<FunctionCost>,
    /// Entry and commit check slots for each state invariant, in commit order.
    pub(crate) invariants: Vec<(usize, usize)>,
    /// Repeated literal uses that share an immutable register. Diagnostic only.
    pub shared_literals: usize,
    /// Number of redundant pure operations in the full expansion.
    pub reused: usize,
    pub(crate) occurrences: Vec<Occurrence>,
    /// Each payload is visible when every enclosing tag equals its required case.
    pub(crate) payloads: BTreeMap<usize, Vec<(usize, i32)>>,
    pub deadline: u32,
    pub fresh: u32,
    pub code: Vec<Op>,
    pub lines: Vec<usize>,
    // Host-only notes on failed contracts. No guest or proof depends on them.
    pub(crate) checks: BTreeMap<usize, String>,
    pub initial: State,
    pub fallback: Image,
    pub inputs: Vec<(String, Port)>,
    pub outputs: Vec<(String, Port)>,
    pub states: Vec<String>,
    pub state_ranges: Vec<(i32, i32)>,
    pub(crate) blocks: Vec<Block>,
    pub instances: Vec<Instance>,
}

impl Program {
    /// Reject attempts to infer a periodic service from a minimum spacing.
    pub fn require_periodic(&self) -> Check<()> {
        if self.release == Release::Every {
            Ok(())
        } else {
            Err(format!(
                "{} is a call or sporadic entry. This operation requires a periodic release.",
                self.name
            ))
        }
    }

    pub fn clock(&self) -> Option<u32> {
        match self.code.first() {
            Some(Op::Clock(j)) => Some(*j),
            _ => None,
        }
    }

    pub fn block_count(&self) -> usize {
        self.blocks.len()
    }

    fn state_limit(&self) -> usize {
        if self.clock().is_some() {
            CLOCK_ACTIVE
        } else {
            STATES
        }
    }
    /// Bind an admitted controller to a profile. This is the runtime API.
    pub fn bind(&self, h: &crate::Profile) -> Check<Task<'_>> {
        let report = crate::analyze(self, h);
        report.require()?;
        let mut task = self.task(h.commit);
        task.clock = self.clock().map(|_| ClockBudget {
            jitter: h.jitter,
            work: report.cost as u32,
        });
        Ok(task)
    }

    /// Unprofiled transition system for functional tests and exploration.
    /// This form checks the language clock limit only. Use bind for replay.
    pub fn task(&self, commit: u32) -> Task<'_> {
        Task {
            code: &self.code,
            initial: self.initial,
            fallback: self.fallback,
            deadline: self.deadline,
            fresh: self.fresh,
            commit,
            clock: None,
        }
    }
    pub fn image(&self, values: &[i32]) -> Check<Image> {
        if values.len() != self.inputs.len() {
            return Err(format!("expected {} inputs", self.inputs.len()));
        }
        let mut image = [0; 128];
        for ((name, p), &n) in self.inputs.iter().zip(values) {
            if p.bit && !(0..=255).contains(&n) {
                return Err(format!("{name} does not fit a byte"));
            }
            p.write(&mut image, n);
        }
        Ok(image)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Ty {
    bit: bool,
    lo: i32,
    hi: i32,
}
const BOOL: Ty = Ty {
    bit: true,
    lo: 0,
    hi: 1,
};
impl Ty {
    fn int(lo: i64, hi: i64) -> Check<Self> {
        if lo > hi || lo < i32::MIN as i64 || hi > i32::MAX as i64 {
            return Err(format!(
                "invalid range or possible i32 overflow [{lo}, {hi}]"
            ));
        }
        Ok(Self {
            bit: false,
            lo: lo as i32,
            hi: hi as i32,
        })
    }
    fn fits(self, target: Self) -> Check<()> {
        if self.bit != target.bit {
            return Err("bool/int mismatch".into());
        }
        if self.lo < target.lo || self.hi > target.hi {
            return Err(format!(
                "range [{}, {}] escapes [{}, {}]",
                self.lo, self.hi, target.lo, target.hi
            ));
        }
        Ok(())
    }
    fn binary(self, op: Bin, r: Self) -> Check<Self> {
        use Bin::*;
        let (a, b, c, d) = (self.lo as i64, self.hi as i64, r.lo as i64, r.hi as i64);
        match op {
            Eq | Ne if self.bit == r.bit => Ok(BOOL),
            And | Or if self.bit && r.bit => Ok(BOOL),
            _ if self.bit || r.bit => Err("incompatible bool operands".into()),
            And | Or => Err("logical operators require bool".into()),
            Lt | Le | Gt | Ge | Eq | Ne => Ok(BOOL),
            Add => Self::int(a + c, b + d),
            Sub => Self::int(a - d, b - c),
            Min => Self::int(a.min(c), b.min(d)),
            Max => Self::int(a.max(c), b.max(d)),
            Mul | Div => {
                if op == Div && c <= 0 && d >= 0 {
                    return Err("divisor may be zero".into());
                }
                let f = |x: i64, y: i64| if op == Mul { x * y } else { x / y };
                let ends = [f(a, c), f(a, d), f(b, c), f(b, d)];
                Self::int(*ends.iter().min().unwrap(), *ends.iter().max().unwrap())
            }
        }
    }
}

type Value = (u8, Ty);
struct Parser<'s> {
    tokens: Vec<&'s str>,
    pos: usize,
    line: usize,
    names: BTreeMap<String, Value>,
    writers: BTreeMap<String, (Destination, Ty)>,
    interface: Option<Interface>,
    uses: BTreeSet<String>,
    assigned: BTreeSet<String>,
    results: BTreeMap<String, Value>,
    post: bool,
    body: bool,
    p: Program,
}
fn tokenize(s: &str) -> Check<Vec<&str>> {
    if !s.is_ascii() {
        return Err("use ASCII outside comments".into());
    }
    let mut rest = s;
    let mut words = vec![];
    while !rest.trim_start().is_empty() {
        rest = rest.trim_start();
        let k = rest
            .bytes()
            .take_while(|c| c.is_ascii_alphanumeric() || *c == b'_')
            .count();
        let n = if k > 0 {
            k
        } else if ["==", "!=", "<=", ">=", "&&", "||"]
            .iter()
            .any(|op| rest.starts_with(op))
        {
            2
        } else {
            1
        };
        words.push(&rest[..n]);
        rest = &rest[n..];
    }
    Ok(words)
}

impl<'s> Parser<'s> {
    fn peek(&self) -> &'s str {
        self.tokens.get(self.pos).copied().unwrap_or("")
    }
    fn take(&mut self) -> Check<&'s str> {
        let w = self.peek();
        if w.is_empty() {
            return Err("unexpected end of line".into());
        }
        self.pos += 1;
        Ok(w)
    }
    fn want(&mut self, s: &str) -> Check<()> {
        if self.take()? != s {
            return Err(format!("expected '{s}'"));
        }
        Ok(())
    }
    fn ident(&mut self) -> Check<String> {
        let w = self.take()?;
        if !w.as_bytes()[0].is_ascii_alphabetic()
            || w.len() > 48
            || matches!(
                w,
                "true"
                    | "false"
                    | "select"
                    | "min"
                    | "max"
                    | "task"
                    | "state"
                    | "input"
                    | "output"
                    | "let"
                    | "next"
                    | "write"
                    | "assert"
                    | "requires"
                    | "ensures"
                    | "result"
                    | "int"
                    | "bool"
            )
        {
            return Err(format!("invalid or reserved name '{w}'"));
        }
        Ok(w.into())
    }
    fn number(&mut self) -> Check<u32> {
        self.take()?
            .parse()
            .map_err(|_| "expected unsigned integer".into())
    }
    fn signed(&mut self) -> Check<i32> {
        let neg = self.peek() == "-";
        if neg {
            self.take()?;
        }
        let n = self.number()? as i64;
        i32::try_from(if neg { -n } else { n }).map_err(|_| "literal outside i32".into())
    }
    fn ty(&mut self) -> Check<Ty> {
        self.want(":")?;
        if self.peek() == "bool" {
            self.take()?;
            return Ok(BOOL);
        }
        self.want("int")?;
        self.want("[")?;
        let a = self.signed()?;
        self.want(",")?;
        let b = self.signed()?;
        self.want("]")?;
        Ty::int(a.into(), b.into())
    }
    fn literal(&mut self, ty: Ty) -> Check<i32> {
        let n = if ty.bit {
            match self.take()? {
                "true" => 1,
                "false" => 0,
                _ => return Err("expected true or false".into()),
            }
        } else {
            self.signed()?
        };
        if n < ty.lo || n > ty.hi {
            return Err("initial or fallback value outside range".into());
        }
        Ok(n)
    }
    fn emit(&mut self, op: Op, ty: Ty) -> Check<Value> {
        let i = u8::try_from(self.p.code.len()).map_err(|_| "scan exceeds 256 instructions")?;
        self.p.code.push(op);
        self.p.lines.push(self.line);
        Ok((i, ty))
    }

    fn expr(&mut self, prec: u8, depth: u8) -> Check<Value> {
        if depth > 32 {
            return Err("expression nesting exceeds 32".into());
        }
        let d = depth + 1;
        let mut a = match self.peek() {
            "result" if self.post => {
                self.take()?;
                self.want("(")?;
                let name = self.ident()?;
                self.want(")")?;
                *self
                    .results
                    .get(&name)
                    .ok_or_else(|| format!("no staged result for '{name}'"))?
            }
            "(" => {
                self.take()?;
                let a = self.expr(0, d)?;
                self.want(")")?;
                a
            }
            "!" => {
                self.take()?;
                let x = self.expr(7, d)?;
                x.1.fits(BOOL)?;
                self.emit(Op::Not(x.0), BOOL)?
            }
            "true" | "false" => {
                let v = self.literal(BOOL)?;
                self.emit(Op::Const(v), BOOL)?
            }
            "min" | "max" | "select" => {
                let name = self.take()?;
                self.want("(")?;
                let x = self.expr(0, d)?;
                self.want(",")?;
                let y = self.expr(0, d)?;
                if name == "select" {
                    self.want(",")?;
                    let z = self.expr(0, d)?;
                    self.want(")")?;
                    self.select(x, y, z)?
                } else {
                    self.want(")")?;
                    let op = if name == "min" { Bin::Min } else { Bin::Max };
                    self.binary(op, x, y)?
                }
            }
            s if s == "-" || s.starts_with(|c: char| c.is_ascii_digit()) => {
                let n = self.signed()?;
                self.emit(Op::Const(n), Ty::int(n.into(), n.into())?)?
            }
            _ => {
                let w = self.take()?;
                if self.peek() == "." {
                    self.take()?;
                    let field = self.ident()?;
                    let key = format!("{w}.{field}");
                    *self
                        .names
                        .get(&key)
                        .ok_or_else(|| format!("unknown block output '{key}'"))?
                } else {
                    *self
                        .names
                        .get(w)
                        .ok_or_else(|| format!("unknown value '{w}'"))?
                }
            }
        };
        loop {
            let (rank, op) = match self.peek() {
                "||" => (1, Bin::Or),
                "&&" => (2, Bin::And),
                "==" => (3, Bin::Eq),
                "!=" => (3, Bin::Ne),
                "<" => (4, Bin::Lt),
                "<=" => (4, Bin::Le),
                ">" => (4, Bin::Gt),
                ">=" => (4, Bin::Ge),
                "+" => (5, Bin::Add),
                "-" => (5, Bin::Sub),
                "*" => (6, Bin::Mul),
                "/" => (6, Bin::Div),
                _ => break,
            };
            if rank < prec {
                break;
            }
            self.take()?;
            let b = self.expr(rank + 1, d)?;
            a = self.binary(op, a, b)?;
        }
        Ok(a)
    }

    fn statement(&mut self, defs: &Definitions) -> Check<()> {
        let kind = self.take()?;
        if self.post && kind != "ensures" {
            return Err("only ensures may follow a postcondition".into());
        }
        if self.p.name.is_empty() {
            if kind != "task" {
                return Err("start with a task header".into());
            }
            self.p.name = self.ident()?;
            self.want("period")?;
            self.p.period = self.number()?;
            self.want("deadline")?;
            self.p.deadline = self.number()?;
            self.want("fresh")?;
            self.p.fresh = self.number()?;
            if self.p.deadline == 0 || self.p.deadline > self.p.period || self.p.fresh == 0 {
                return Err("require 0 < deadline <= period and positive freshness".into());
            }
        } else if kind == "clock" {
            if self.interface.is_some() || !self.p.code.is_empty() || !self.p.outputs.is_empty() {
                return Err("clock must occur once, immediately after the task header".into());
            }
            self.want("jitter")?;
            let j = self.number()?;
            if j >= self.p.deadline || j > i32::MAX as u32 {
                return Err(
                    "clock jitter must fit a signed 32-bit value and be below the deadline".into(),
                );
            }
            self.emit(Op::Clock(j), Ty::int(0, j.into())?)?;
        } else if matches!(kind, "assert" | "requires" | "ensures") {
            if kind == "requires" && self.body {
                return Err("requires must precede assertions and writers".into());
            }
            self.post = kind == "ensures";
            self.body |= kind != "requires";
            let a = self.expr(0, 0)?;
            a.1.fits(BOOL)?;
            self.emit(
                match kind {
                    // Only the task may restrict the environment. Every block
                    // requirement is an executable obligation at its call site.
                    "requires" if self.interface.is_none() => Op::Require(a.0),
                    "ensures" => Op::Ensure(a.0),
                    _ => Op::Assert(a.0),
                },
                BOOL,
            )?;
        } else if kind == "write" || kind == "next" {
            self.body = true;
            let name = self.ident()?;
            let &(dest, ty) = self
                .writers
                .get(&name)
                .ok_or_else(|| format!("unknown destination '{name}'"))?;
            if (kind == "next") != matches!(dest, Destination::State(_))
                || !self.assigned.insert(name.clone())
            {
                return Err(format!("wrong or duplicate writer for '{name}'"));
            }
            self.want("=")?;
            let a = self.expr(0, 0)?;
            a.1.fits(ty)?;
            let staged = match dest {
                Destination::Physical(p) => self.emit(Op::Write(p, a.0), ty)?,
                Destination::State(k) => self.emit(Op::Next(k, a.0), ty)?,
                // Exports are immutable registers. A physical output is only
                // written by the surrounding task, once per destination.
                Destination::Export => (a.0, ty),
            };
            self.results.insert(name, staged);
        } else {
            let name = self.ident()?;
            if self.names.contains_key(&name)
                || self.writers.contains_key(&name)
                || self.uses.contains(&name)
            {
                return Err(format!("duplicate name '{name}'"));
            }
            match kind {
                "use" => self.instantiate(name, defs)?,
                "rise" | "fall" | "delay" => self.temporal(kind, name)?,
                "input" | "output" if self.interface.is_some() => self.formal(kind, name)?,
                "input" | "output" => {
                    let ty = self.ty()?;
                    self.want("at")?;
                    let at = self.number()? as usize;
                    let width = if ty.bit { 1 } else { 4 };
                    if at > 128 - width {
                        return Err("port exceeds 128-byte image".into());
                    }
                    let p = Port {
                        at: at as u8,
                        bit: ty.bit,
                        low: ty.lo,
                        high: ty.hi,
                    };
                    let ports = if kind == "input" {
                        &self.p.inputs
                    } else {
                        &self.p.outputs
                    };
                    if ports.iter().any(|(_, q)| {
                        at < (q.at as usize) + if q.bit { 1 } else { 4 }
                            && (q.at as usize) < at + width
                    }) {
                        return Err("overlapping ports in image".into());
                    }
                    if kind == "input" {
                        let a = self.emit(Op::Input(p), ty)?;
                        self.names.insert(name.clone(), a);
                        self.p.inputs.push((name, p));
                    } else {
                        self.want("fallback")?;
                        let n = self.literal(ty)?;
                        p.write(&mut self.p.fallback, n);
                        self.writers
                            .insert(name.clone(), (Destination::Physical(p), ty));
                        self.p.outputs.push((name, p));
                    }
                }
                "state" => {
                    let k = self.p.states.len();
                    if k >= self.p.state_limit() {
                        return Err(format!("more than {} state cells", self.p.state_limit()));
                    }
                    let ty = self.ty()?;
                    self.want("=")?;
                    self.p.initial[k] = self.literal(ty)?;
                    self.p.states.push(name.clone());
                    self.p.state_ranges.push((ty.lo, ty.hi));
                    let a = self.emit(Op::Old(k as u8), ty)?;
                    self.names.insert(name.clone(), a);
                    self.writers.insert(name, (Destination::State(k as u8), ty));
                }
                "let" => {
                    self.want("=")?;
                    let a = self.expr(0, 0)?;
                    self.names.insert(name, a);
                }
                _ => return Err(format!("unsupported statement '{kind}'")),
            }
        }
        if self.peek() != "" {
            return Err(format!("unexpected token '{}'", self.peek()));
        }
        Ok(())
    }
}

fn empty<'s>() -> Parser<'s> {
    Parser {
        interface: None,
        uses: BTreeSet::new(),
        tokens: vec![],
        pos: 0,
        line: 0,
        names: BTreeMap::new(),
        writers: BTreeMap::new(),
        assigned: BTreeSet::new(),
        results: BTreeMap::new(),
        body: false,
        post: false,
        p: Program {
            name: String::new(),
            period: 0,
            release: Release::Every,
            functions: vec![],
            invariants: vec![],
            shared_literals: 0,
            reused: 0,
            occurrences: vec![],
            payloads: BTreeMap::new(),
            deadline: 0,
            fresh: 0,
            code: vec![],
            lines: vec![],
            checks: BTreeMap::new(),
            initial: [0; STATES],
            fallback: [0; 128],
            inputs: vec![],
            outputs: vec![],
            states: vec![],
            state_ranges: vec![],
            blocks: vec![],
            instances: vec![],
        },
    }
}

pub fn compile(source: &str) -> Check<Program> {
    let head = source
        .lines()
        .map(str::trim_start)
        .find(|line| !line.is_empty() && !line.starts_with('#') && !line.starts_with("//"))
        .unwrap_or("");
    if matches!(
        head.split_whitespace().next(),
        Some("task" | "block") | None
    ) {
        instances::compile(source)
    } else {
        functions::compile(source)
    }
}
