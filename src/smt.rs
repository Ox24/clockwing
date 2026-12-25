//! One-step obligations over mathematical integers with explicit i32 bounds.
//! Check preconditions at initialization before searching all allowed states.
use crate::{core::*, Program};
use std::fmt::Write;

fn lit(n: i32) -> String {
    if n < 0 {
        format!("(- {})", n.unsigned_abs())
    } else {
        n.to_string()
    }
}

fn bounds(reg: char, i: usize, a: i32, b: i32) -> String {
    format!("(<= {} {reg}{i} {})", lit(a), lit(b))
}

fn expression(reg: char, op: Bin, x: u8, y: u8) -> String {
    let b = |op| format!("(ite ({op} {reg}{x} {reg}{y}) 1 0)");
    let a = |op| format!("({op} {reg}{x} {reg}{y})");
    use Bin::*;
    match op {
        Add => a("+"),
        Sub => a("-"),
        Mul => a("*"),
        Div => format!("(quot {reg}{x} {reg}{y})"),
        Min | And => format!("(ite (<= {reg}{x} {reg}{y}) {reg}{x} {reg}{y})"),
        Max | Or => format!("(ite (>= {reg}{x} {reg}{y}) {reg}{x} {reg}{y})"),
        Lt => b("<"),
        Le => b("<="),
        Gt => b(">"),
        Ge => b(">="),
        Eq => b("="),
        Ne => b("distinct"),
    }
}

pub(super) const PRELUDE: &str = "(set-logic QF_NIA)
(define-fun mag ((x Int)) Int (ite (< x 0) (- x) x))
(define-fun quot ((a Int) (b Int)) Int
  (let ((q (div (mag a) (mag b)))) (ite (= (< a 0) (< b 0)) q (- q))))
";

pub(super) fn evaluate(s: &mut String, p: &Program, alternative: bool) -> Vec<String> {
    let reg = if alternative { 'w' } else { 'v' };
    let mut goals = vec![];
    for (i, &op) in p.code.iter().enumerate() {
        writeln!(s, "; {}: {op:?}", p.lines[i]).unwrap();
        let symbol = match op {
            Op::Clock(j) => Some((0, j as i32)),
            Op::Input(port) => Some((port.low, port.high)),
            Op::Old(k) => Some(p.state_ranges[k as usize]),
            _ => None,
        };
        // A second evaluation shares all observations but frees every
        // destination. Register names stay separate even across branches.
        if alternative {
            let choice = match op {
                Op::Write(q, _) => Some((q.low, q.high)),
                Op::Next(k, _) => Some(p.state_ranges[k as usize]),
                _ => None,
            };
            if let Some((lo, hi)) = choice {
                writeln!(
                    s,
                    "(declare-const {reg}{i} Int)\n(assert {})",
                    bounds(reg, i, lo, hi)
                )
                .unwrap();
                continue;
            }
            if symbol.is_some() {
                writeln!(
                    s,
                    "(declare-const {reg}{i} Int)\n(assert (= {reg}{i} v{i}))"
                )
                .unwrap();
                continue;
            }
        }
        if let Some((lo, hi)) = symbol {
            writeln!(
                s,
                "(declare-const {reg}{i} Int)\n(assert {})",
                bounds(reg, i, lo, hi)
            )
            .unwrap();
            continue;
        }
        let term = match op {
            Op::Clock(_) | Op::Input(_) | Op::Old(_) => unreachable!(),
            Op::Const(n) => lit(n),
            Op::Not(k) => format!("(- 1 {reg}{k})"),
            Op::Binary(b, l, r) => {
                if b == Bin::Div {
                    goals.push(format!("(distinct {reg}{r} 0)"))
                }
                expression(reg, b, l, r)
            }
            Op::Select(c, t, f) => format!("(ite (= {reg}{c} 1) {reg}{t} {reg}{f})"),
            Op::Next(k, a) => {
                let (lo, hi) = p.state_ranges[k as usize];
                goals.push(bounds(reg, a as usize, lo, hi));
                format!("{reg}{a}")
            }
            Op::Write(port, a) => {
                goals.push(bounds(reg, a as usize, port.low, port.high));
                format!("{reg}{a}")
            }
            Op::Require(a) => {
                writeln!(s, "(assert (= {reg}{a} 1))").unwrap();
                continue;
            }
            Op::Assert(a) | Op::Ensure(a) => {
                goals.push(format!("(= {reg}{a} 1)"));
                continue;
            }
        };
        // Declare with equalities so shared subexpressions remain shared in the text.
        writeln!(
            s,
            "(declare-const {reg}{i} Int)\n(assert (= {reg}{i} {term}))"
        )
        .unwrap();
        goals.push(bounds(reg, i, i32::MIN, i32::MAX));
    }
    goals
}

pub(super) fn initial(s: &mut String, p: &Program) {
    for (i, op) in p.code.iter().enumerate() {
        if let Op::Old(k) = op {
            writeln!(s, "(assert (= v{i} {}))", lit(p.initial[*k as usize])).unwrap();
        }
    }
}

pub fn smt(p: &Program) -> String {
    let mut s = format!("; Clockwing: expected replies sat and unsat, in that order.\n{PRELUDE}");
    let goals = evaluate(&mut s, p, false);
    s.push_str("; At least one admissible input at initialization.\n(push 1)\n");
    initial(&mut s, p);
    writeln!(
        s,
        "(check-sat)\n(pop 1)\n; Any violation over the entire declared box?\n(assert (not (and {})))\n(check-sat)",
        goals.join("\n  ")
    )
    .unwrap();
    s
}

/// A common set of names for the optional SMT script and the host's own
/// replay. Do not copy arbitrary solver output into a diagnostic.
pub(super) fn labels(p: &Program) -> Vec<(String, usize)> {
    let mut names: Vec<(String, usize)> = vec![];
    for (i, op) in p.code.iter().enumerate() {
        let name = match *op {
            Op::Clock(_) => "snapshot_offset".to_string(),
            Op::Input(q) => format!(
                "input_{}",
                p.inputs.iter().find(|(_, port)| *port == q).unwrap().0
            ),
            Op::Old(k) => format!("old_{}", p.states[k as usize]),
            Op::Write(q, _) => {
                let (name, _) = p.outputs.iter().find(|(_, port)| *port == q).unwrap();
                format!("output_{name}")
            }
            Op::Next(k, _) => format!("next_{}", p.states[k as usize]),
            Op::Assert(a) | Op::Ensure(a) => {
                let mut label = format!("check_line_{}", p.lines[i]);
                if let Some(call) = p.owner(i) {
                    label.push('.');
                    label.push_str(&call.path);
                }
                // One source check may be expanded once per iteration or
                // call. Keep the first label and distinguish later slots.
                if names.iter().any(|(name, _)| name == &label) {
                    label.push_str(&format!(".slot{i}"));
                }
                names.push((label, a as usize));
                continue;
            }
            _ => continue,
        };
        // Source names are bounded ASCII identifiers. Brackets in a
        // flattened array path require an SMT-LIB quoted symbol.
        let name = if name.contains('[') {
            format!("|{name}|")
        } else {
            name
        };
        names.push((name, i));
    }
    names
}

/// Request an interpretable model only after the violation query was satisfiable.
pub fn witness(p: &Program) -> String {
    let mut query = smt(p);
    let mut names = vec![];
    for (name, i) in labels(p) {
        writeln!(query, "(define-fun {name} () Int v{i})").unwrap();
        names.push(name);
    }
    if !names.is_empty() {
        writeln!(query, "(get-value ({}))", names.join(" ")).unwrap();
    }
    query
}
