//! Structured programs share the register and value semantics with the
//! original task language. No function call, loop or pointer reaches the guest.
use super::{empty, Program, Ty, BOOL};
use crate::{core::*, Check};
use std::collections::{BTreeMap, BTreeSet};

mod execute;
mod flow;
mod horizon;
mod inspect;
mod interpret;
mod lower;
mod parse;
mod value;
pub use execute::{
    append_tests, compare_return, evaluate, failing_test, simulate, test_program, trace_calls,
    FailingTest, Simulation,
};
pub(crate) use execute::{reproduce, trace_source};
pub use inspect::inspect;
pub(crate) use inspect::inspect_source;
pub use lower::compile;
pub use parse::format_source;
use value::{Atom, Data, Enumeration, Source, Type};

const MAX_AGGREGATE: usize = 128;
const MAX_DEPTH: usize = 32;
const MAX_REPEAT: usize = 128;
const MAX_FRAMES: usize = 12;
const MAX_STEPS: usize = 8192;

/// A callback carries a per-invocation bound only. A periodic schedule and
/// a minimum interarrival contract are distinct even for equal intervals.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Release {
    Call,
    Every,
    Sporadic,
}

#[derive(Debug)]
pub struct FunctionCost {
    pub name: String,
    pub line: usize,
    pub start: usize,
    pub end: usize,
    pub budget: Option<usize>,
    pub history: Option<usize>,
}

/// Only the public function table crosses a named module boundary.
/// Keys never contain a dot in the source lexer. The full name therefore
/// identifies a unique pair of source names, including for a size family.
#[derive(Clone, Default)]
struct Scope {
    modules: BTreeSet<String>,
    exports: BTreeSet<String>,
    bindings: BTreeMap<String, String>,
}

impl Scope {
    fn public(&self, name: &str) -> bool {
        !name.contains('.') || self.exports.contains(name.split('[').next().unwrap())
    }

    fn resolve(&self, name: String) -> String {
        self.bindings.get(&name).cloned().unwrap_or(name)
    }

    fn selector(&self, key: &str) -> String {
        let head = key.split('[').next().unwrap();
        let target = self.bindings.get(head).map_or(head, String::as_str);
        format!("{target}{}", &key[head.len()..])
    }
}

#[derive(Default)]
struct Module {
    scope: Scope,
    // Last token of the complete top-level declaration for each member.
    // All sizes and all functions in a named module share a boundary.
    through: Vec<usize>,
    types: BTreeMap<String, Type>,
    constants: BTreeMap<String, Data>,
    // The first function which can use each module constant. Bodies are
    // lowered after parsing the file, but names are resolved at definition.
    constant_at: BTreeMap<String, usize>,
    // Completed families only. A member may call an earlier family but
    // cannot refer to its own declaration, even at another size.
    families: BTreeMap<String, (u32, u32)>,
    functions: Vec<Function>,
    entry: Option<Entry>,
}

impl Module {
    fn declared(&self, name: &str) -> bool {
        self.types.contains_key(name)
            || self.constants.contains_key(name)
            || self.families.contains_key(name)
            || self.scope.bindings.contains_key(name)
            || self.functions.iter().any(|f| f.name == name)
    }

    fn unavailable(&self, full: &str) -> String {
        if self.families.contains_key(full) || self.functions.iter().any(|f| f.name == full) {
            format!("'{full}' is a private helper — import an exported function")
        } else {
            format!("no exported function '{full}'")
        }
    }

    fn constant(&self, name: &str, definition: usize) -> Option<&Data> {
        let start = *self.constant_at.get(name)?;
        if start > definition {
            return None;
        }
        self.constants.get(name)
    }
}

struct Entry {
    line: usize,
    name: String,
    release: Release,
    separation: u32,
    deadline: u32,
    fresh: u32,
    fallback: Data,
}

struct Function {
    name: String,
    shared: bool,
    size: Option<(String, u32)>,
    params: Vec<(String, Type)>,
    output: Type,
    budget: Option<usize>,
    history: Option<usize>,
    requires: Vec<Expr>,
    ensures: Vec<Expr>,
    invariants: Vec<Expr>,
    cells: Vec<(String, Type, Data, usize)>,
    code: Vec<Line>,
    line: usize,
}

struct Line {
    line: usize,
    action: Action,
}

#[derive(Clone, Copy)]
enum Update {
    Binary(Bin),
    Remainder,
}

enum Action {
    Jump(bool),
    Step(String, Option<Type>, String, Vec<Expr>, Option<Box<Expr>>),
    Bind(String, bool, Option<Type>, Expr),
    Set(String, Vec<Member>, Option<Update>, Expr),
    Check(Expr),
    For(String, Expr, Option<Expr>, Vec<Line>),
    While(Expr, usize, Vec<Line>),
    If(Expr, Vec<Line>, Vec<Line>),
    Match(Expr, Vec<(Pattern, Vec<Line>)>),
    Unpack(Expr, String, Vec<Line>, Vec<Line>),
    Return(Expr),
}

enum Member {
    Index(Expr),
    Field(String),
}

struct Expr {
    // Keep the original line for listing, execution and proof diagnostics.
    // Syntax diagnostics can point to an operator on a different line.
    line: usize,
    focus: Location,
    depth: usize,
    node: Node,
}

struct Pattern {
    label: Atom,
    binder: Option<String>,
}

struct Fold {
    item: String,
    start: Expr,
    end: Option<Expr>,
    name: String,
    ty: Type,
    seed: Expr,
    body: Expr,
}

enum Node {
    Const(Data),
    Inject(std::rc::Rc<Enumeration>, usize, Box<Expr>),
    Name(String),
    Record(String, Vec<(String, Expr)>),
    Array(Vec<Expr>),
    Repeat(Box<Expr>, usize),
    Access(Box<Expr>, Box<Member>),
    Call(String, Vec<Expr>),
    Neg(Box<Expr>),
    Not(Box<Expr>),
    Binary(Bin, Box<Expr>, Box<Expr>),
    Remainder(Box<Expr>, Box<Expr>),
    Choice(Box<Expr>, Box<Expr>, Box<Expr>),
    Match(Box<Expr>, Vec<(Pattern, Expr)>),
    Reduce(Bin, String, Box<Expr>, Option<Box<Expr>>, Box<Expr>),
    Map(String, Box<Expr>, Option<Box<Expr>>, Box<Expr>),
    Fold(Box<Fold>),
    Unpack(Box<Expr>, String, Box<Expr>, Box<Expr>),
}

#[derive(Clone, Copy, Default)]
struct Location {
    line: u32,
    column: u32,
}
impl Location {
    fn annotate(self, fallback: usize, why: String) -> String {
        if why.starts_with("line ") {
            why
        } else if self.column == 0 {
            format!("line {fallback} — {why}")
        } else {
            format!("line {} column {} — {why}", self.line, self.column)
        }
    }
}

impl Expr {
    fn focused(mut self, site: Location) -> Self {
        self.focus = site;
        self
    }
    fn error(&self, why: String) -> String {
        self.focus.annotate(self.line, why)
    }
    fn new(line: usize, node: Node) -> Check<Self> {
        use Node::*;
        let depth = 1 + match &node {
            Const(_) | Name(_) => 0,
            Record(_, fields) => fields.iter().map(|(_, x)| x.depth).max().unwrap_or(0),
            Array(items) | Call(_, items) => items.iter().map(|x| x.depth).max().unwrap_or(0),
            Repeat(x, _) | Neg(x) | Not(x) | Inject(_, _, x) => x.depth,
            Binary(_, a, b) | Remainder(a, b) => a.depth.max(b.depth),
            Reduce(_, _, x, end, term) | Map(_, x, end, term) => x
                .depth
                .max(end.as_ref().map_or(0, |t| t.depth))
                .max(term.depth),
            Fold(f) => f
                .start
                .depth
                .max(f.end.as_ref().map_or(0, |t| t.depth))
                .max(f.seed.depth)
                .max(f.body.depth),
            Match(x, arms) => x
                .depth
                .max(arms.iter().map(|(_, a)| a.depth).max().unwrap_or(0)),
            Choice(c, a, b) | Unpack(c, _, a, b) => a.depth.max(b.depth).max(c.depth),
            Access(x, m) => x.depth.max(match m.as_ref() {
                Member::Index(i) => i.depth,
                Member::Field(_) => 0,
            }),
        };
        if depth > MAX_DEPTH {
            return Err(format!(
                "line {line} — expression nesting exceeds {MAX_DEPTH}"
            ));
        }
        Ok(Self {
            line,
            depth,
            node,
            focus: Location::default(),
        })
    }
}

/// A non-deployed function uses a private analysis image. The zero timing
/// fields cannot satisfy host admission. No deadline is inferred from them.
pub(crate) fn definitions(src: &str) -> Check<Vec<Program>> {
    expanded(&parse::program(src)?)
}

pub(crate) struct ParsedLibrary<'a> {
    pub tokens: Vec<&'a str>,
    pub through: Vec<usize>,
    pub programs: Vec<Program>,
}

pub(crate) fn scoped(src: &str) -> Check<ParsedLibrary<'_>> {
    let m = parse::program(src)?;
    let programs = expanded(&m)?;
    Ok(ParsedLibrary {
        tokens: parse::words(src)?,
        through: m.through,
        programs,
    })
}

/// Keep whole-library verification and callable interfaces distinct.
/// Private helpers still participate in every type and resource check.
pub(crate) fn interface(src: &str, name: &str) -> Check<(Vec<Program>, String)> {
    let m = parse::program(src)?;
    let selection = m.scope.selector(name);
    let mut list = expanded(&m)?;
    list.retain(|p| m.scope.public(&p.name));
    Ok((list, selection))
}

fn expanded(m: &Module) -> Check<Vec<Program>> {
    if let Some(e) = &m.entry {
        if !m.functions.iter().any(|f| f.name == e.name) {
            return Err(format!("line {} — unknown entry '{}'", e.line, e.name));
        }
    }
    m.functions
        .iter()
        .map(|f| {
            let local = Entry {
                line: f.line,
                name: f.name.clone(),
                release: Release::Call,
                separation: 0,
                deadline: 0,
                fresh: 0,
                fallback: f.output.zero(),
            };
            let entry = m
                .entry
                .as_ref()
                .filter(|e| e.name == f.name)
                .unwrap_or(&local);
            lower::expand(m, entry).map_err(|why| format!("{} · {why}", f.name))
        })
        .collect()
}

pub fn check_definitions(src: &str) -> Check<String> {
    use std::fmt::Write;
    let programs = definitions(src)?;
    let mut report = String::new();
    for p in &programs {
        writeln!(
            report,
            "{} · operations {} · input scalars {} · result scalars {} · persistent cells {}",
            p.name,
            p.code.len(),
            p.inputs.len(),
            p.outputs.len(),
            p.states.len()
        )
        .unwrap();
        if let Some(detail) = p.sharing_report() {
            writeln!(report, "  {detail}").unwrap();
        }
        if !p.invariants.is_empty() {
            writeln!(
                report,
                "  state invariants {} · initial values checked · preservation needs verification",
                p.invariants.len()
            )
            .unwrap();
        }
        if let Some(depth) = p.functions.first().and_then(|f| f.history) {
            writeln!(
                report,
                "  history {depth} · structural check passed for result values"
            )
            .unwrap();
        }
    }
    report.push_str("Types, ranges, bounded control flow and storage checked for every definition. No contract or timing proof.");
    if programs.iter().any(|p| p.name.contains('[')) {
        report.push_str(
            "\nIncludes every declared size. Use 'clockwing verify FILE' to check all contracts.",
        );
    }
    Ok(report)
}

impl Expr {
    /// A pure right operand without calls cannot create a path-dependent
    /// obligation. Avoid charging a redundant predicate in that case.
    fn has_call(&self) -> bool {
        use Node::*;
        match &self.node {
            Call(..) => true,
            Const(_) | Name(_) => false,
            Record(_, fields) => fields.iter().any(|(_, v)| v.has_call()),
            Array(xs) => xs.iter().any(Expr::has_call),
            Repeat(x, _) | Neg(x) | Not(x) | Inject(_, _, x) => x.has_call(),
            Binary(_, a, b) | Remainder(a, b) => a.has_call() || b.has_call(),
            Reduce(_, _, x, end, term) | Map(_, x, end, term) => {
                x.has_call() || end.as_ref().is_some_and(|t| t.has_call()) || term.has_call()
            }
            Fold(f) => {
                f.start.has_call()
                    || f.end.as_ref().is_some_and(Expr::has_call)
                    || f.seed.has_call()
                    || f.body.has_call()
            }
            Match(x, arms) => x.has_call() || arms.iter().any(|(_, v)| v.has_call()),
            Choice(x, a, b) | Unpack(x, _, a, b) => x.has_call() || a.has_call() || b.has_call(),
            Access(x, part) => {
                x.has_call() || matches!(part.as_ref(),Member::Index(i) if i.has_call())
            }
        }
    }
}
