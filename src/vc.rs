//! Functional verification conditions. Reify the checked instruction list as
//! straight-line mathematical integer expressions with explicit range obligations.
use crate::{core::*, Program};
use std::fmt::Write;

fn term(op: Bin, l: u8, r: u8) -> String {
    use Bin::*;
    let cmp = |s| format!("if v{l} {s} v{r} then 1 else 0");
    match op {
        Add => format!("v{l} + v{r}"),
        Sub => format!("v{l} - v{r}"),
        Mul => format!("v{l} * v{r}"),
        Div => format!("truncDiv v{l} v{r}"),
        Eq => cmp("="),
        Ne => cmp("≠"),
        Gt => cmp(">"),
        Lt => cmp("<"),
        Ge => cmp("≥"),
        Le => cmp("≤"),
        And | Min => format!("min v{l} v{r}"),
        Or | Max => format!("max v{l} v{r}"),
    }
}

pub fn vc(p: &Program) -> String {
    let mut args = String::new();
    let mut values = String::new();
    let mut defs = String::new();
    let mut domains = vec![];
    let mut goals = vec![];
    for (i, &op) in p.code.iter().enumerate() {
        let var = match op {
            Op::Input(q) => Some((q.low, q.high)),
            Op::Old(k) => Some(p.state_ranges[k as usize]),
            _ => None,
        };
        if let Some((lo, hi)) = var {
            write!(args, " (v{i} : Int)").unwrap();
            write!(values, " v{i}").unwrap();
            domains.push(format!("({lo} ≤ v{i} ∧ v{i} ≤ {hi})"));
            continue;
        }
        let e = match op {
            Op::Const(n) => n.to_string(),
            Op::Not(k) => format!("1 - v{k}"),
            Op::Binary(b, l, r) => {
                if b == Bin::Div {
                    goals.push(format!("v{r} ≠ 0"))
                }
                term(b, l, r)
            }
            Op::Select(c, t, f) => format!("if v{c} = 1 then v{t} else v{f}"),
            Op::Write(q, k) => {
                goals.push(format!("({} ≤ v{k} ∧ v{k} ≤ {})", q.low, q.high));
                format!("v{k}")
            }
            Op::Next(s, k) => {
                let (lo, hi) = p.state_ranges[s as usize];
                goals.push(format!("({lo} ≤ v{k} ∧ v{k} ≤ {hi})"));
                format!("v{k}")
            }
            Op::Require(k) => {
                domains.push(format!("v{k} = 1"));
                continue;
            }
            Op::Ensure(k) | Op::Assert(k) => {
                goals.push(format!("v{k} = 1"));
                continue;
            }
            Op::Input(_) | Op::Old(_) => unreachable!(),
        };
        writeln!(defs, "  let v{i} : Int := {e}  -- line {}", p.lines[i]).unwrap();
        if matches!(op, Op::Binary(..) | Op::Not(..) | Op::Select(..)) {
            goals.push(format!("(-2147483648 ≤ v{i} ∧ v{i} ≤ 2147483647)"));
        }
    }
    if domains.is_empty() {
        domains.push("True".into())
    }
    format!(
        "import Std
namespace Scan
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

def truncDiv (a b : Int) : Int :=
  if a < 0 then (if b < 0 then (-a) / (-b) else -((-a) / b))
  else (if b < 0 then -(a / (-b)) else a / b)

def contract{args} : Prop :=
{defs}  ({}) →
    {}

theorem correct{args} : contract{values} := by
  unfold contract
  simp only [truncDiv] <;> omega
#print axioms correct
end Scan
",
        domains.join(" ∧ "),
        goals.join(" ∧\n    ")
    )
}
