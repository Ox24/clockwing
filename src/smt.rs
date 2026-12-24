//! One-step obligations over mathematical integers with explicit i32 bounds.
//! Check the precondition domain separately to avoid a vacuous unsat result.
use crate::{core::*, Program};
use std::fmt::Write;

fn lit(n: i32) -> String {
    if n < 0 {
        format!("(- {})", n.unsigned_abs())
    } else {
        n.to_string()
    }
}

fn bounds(i: usize, a: i32, b: i32) -> String {
    format!("(<= {} v{i} {})", lit(a), lit(b))
}

fn expression(op: Bin, x: u8, y: u8) -> String {
    let b = |op| format!("(ite ({op} v{x} v{y}) 1 0)");
    let a = |op| format!("({op} v{x} v{y})");
    use Bin::*;
    match op {
        Add => a("+"),
        Sub => a("-"),
        Mul => a("*"),
        Div => format!("(quot v{x} v{y})"),
        Min | And => format!("(ite (<= v{x} v{y}) v{x} v{y})"),
        Max | Or => format!("(ite (>= v{x} v{y}) v{x} v{y})"),
        Lt => b("<"),
        Le => b("<="),
        Gt => b(">"),
        Ge => b(">="),
        Eq => b("="),
        Ne => b("distinct"),
    }
}

pub fn smt(p: &Program) -> String {
    let mut s = String::from(
        "; Clockwing: expected replies sat and unsat, in that order.
(set-logic QF_NIA)
(define-fun mag ((x Int)) Int (ite (< x 0) (- x) x))
(define-fun quot ((a Int) (b Int)) Int
  (let ((q (div (mag a) (mag b)))) (ite (= (< a 0) (< b 0)) q (- q))))
",
    );
    let mut goals = vec![];
    for (i, &op) in p.code.iter().enumerate() {
        writeln!(s, "; {}: {op:?}", p.lines[i]).unwrap();
        let symbol = match op {
            Op::Input(port) => Some((port.low, port.high)),
            Op::Old(k) => Some(p.state_ranges[k as usize]),
            _ => None,
        };
        if let Some((lo, hi)) = symbol {
            writeln!(
                s,
                "(declare-const v{i} Int)\n(assert {})",
                bounds(i, lo, hi)
            )
            .unwrap();
            continue;
        }
        let term = match op {
            Op::Input(_) | Op::Old(_) => unreachable!(),
            Op::Const(n) => lit(n),
            Op::Not(k) => format!("(- 1 v{k})"),
            Op::Binary(b, l, r) => {
                if b == Bin::Div {
                    goals.push(format!("(distinct v{r} 0)"))
                }
                expression(b, l, r)
            }
            Op::Select(c, t, f) => format!("(ite (= v{c} 1) v{t} v{f})"),
            Op::Next(k, a) => {
                let (lo, hi) = p.state_ranges[k as usize];
                goals.push(bounds(a as usize, lo, hi));
                format!("v{a}")
            }
            Op::Write(port, a) => {
                goals.push(bounds(a as usize, port.low, port.high));
                format!("v{a}")
            }
            Op::Require(a) => {
                writeln!(s, "(assert (= v{a} 1))").unwrap();
                continue;
            }
            Op::Assert(a) | Op::Ensure(a) => {
                goals.push(format!("(= v{a} 1)"));
                continue;
            }
        };
        // Declare with equalities so shared subexpressions remain shared in the text.
        writeln!(s, "(declare-const v{i} Int)\n(assert (= v{i} {term}))").unwrap();
        goals.push(bounds(i, i32::MIN, i32::MAX));
    }
    writeln!(
        s,
        "(check-sat)\n(assert (not (and {})))\n(check-sat)",
        goals.join("\n  ")
    )
    .unwrap();
    s
}
