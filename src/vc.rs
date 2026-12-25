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

pub(crate) fn listing(p: &Program) -> String {
    let mut s = String::from("def program : List ClockwingIR.Instr := [\n");
    for (i, &op) in p.code.iter().enumerate() {
        let line = match op {
            Op::Clock(j) => format!(".clock {j}"),
            Op::Input(q) => format!(".input {} ({}) ({}) {}", q.at, q.low, q.high, q.bit),
            Op::Old(k) => {
                let (lo, hi) = p.state_ranges[k as usize];
                format!(".old {k} ({lo}) ({hi}) ({})", p.initial[k as usize])
            }
            Op::Const(n) => format!(".literal ({n})"),
            Op::Not(k) => format!(".inv {k}"),
            Op::Binary(b, l, r) => format!(".binary .{b:?} {l} {r}").to_lowercase(),
            Op::Select(c, t, f) => format!(".select {c} {t} {f}"),
            Op::Write(q, k) => format!(
                ".write {} {k} ({}) ({}) {} ({})",
                q.at,
                q.low,
                q.high,
                q.bit,
                q.read(&p.fallback)
            ),
            Op::Next(a, k) => {
                let (lo, hi) = p.state_ranges[a as usize];
                format!(".next {a} {k} ({lo}) ({hi})")
            }
            Op::Require(k) => format!(".require {k}"),
            Op::Assert(k) => format!(".check {k}"),
            Op::Ensure(k) => format!(".ensure {k}"),
        };
        writeln!(
            s,
            "  {line}{} -- slot {i}",
            if i + 1 == p.code.len() { "" } else { "," }
        )
        .unwrap();
    }
    writeln!(
        s,
        "]\ntheorem shape : ClockwingIR.refs 0 program = true ∧ program.length = {} := by decide",
        p.code.len()
    )
    .unwrap();
    let fields = |ports: &[(String, Port)], output: bool| {
        ports
            .iter()
            .map(|(_, q)| {
                let seed = if output { q.read(&p.fallback) } else { 0 };
                format!(
                    "⟨{}, {}, {}, {}, {seed}⟩",
                    q.at,
                    if q.bit { 1 } else { 4 },
                    q.low,
                    q.high
                )
            })
            .collect::<Vec<_>>()
            .join(", ")
    };
    let states = p
        .state_ranges
        .iter()
        .enumerate()
        .map(|(i, (l, h))| format!("⟨{i}, 1, {l}, {h}, {}⟩", p.initial[i]))
        .collect::<Vec<_>>()
        .join(", ");
    writeln!(
        s,
        "def inputs : List ClockwingIR.Field := [{}]
def outputs : List ClockwingIR.Field := [{}]
def cellsDeclared : List ClockwingIR.Field := [{states}]
theorem layout : ClockwingIR.validLayout inputs outputs cellsDeclared program = true := by decide
#print axioms layout",
        fields(&p.inputs, false),
        fields(&p.outputs, true)
    )
    .unwrap();
    s
}

fn conjunction(items: Vec<String>) -> String {
    items
        .into_iter()
        .fold("True".into(), |s, t| format!("({s} ∧\n      {t})"))
}

// The generated proofs use Lean's bundled case analysis tactic API.
// Keep the primitive IR prefix unchanged for older, task-only proofs.
pub(crate) const TACTICS: &str = "import Lean.Meta.Tactic.Cases\nimport Lean.Meta.Tactic.Generalize\nimport Lean.Elab.Tactic.Basic\n";

pub fn vc(p: &Program) -> String {
    build(p, true)
}

pub(crate) fn build(p: &Program, embed: bool) -> String {
    let mut prefix = String::from(include_str!("../proofs/IR.lean"));
    let methods = if p.functions.is_empty() {
        "  rw [bridge]
  unfold contract
  first
  | simp [truncDiv] <;> omega
  | simp only [truncDiv, true_and] <;> omega"
    } else {
        if embed {
            prefix.insert_str(0, TACTICS);
            for source in [
                include_str!("../proofs/Clockwing/Semantics.lean"),
                include_str!("../proofs/Intervals.lean"),
            ] {
                crate::refine::origin::library(&mut prefix, source);
            }
        }
        "  first
  | apply ClockwingBounds.automatic <;> decide +kernel
  | unfold program; clockwing_remaining
  | apply ClockwingBounds.safe
    · decide +kernel
    · first
      | exact fun _ => ClockwingBounds.plain _ _ _ _ _ (by decide +kernel)
      | dsimp only [program,ClockwingBounds.Checks,ClockwingBounds.explicit,ClockwingLower.Logic.domain,
          ClockwingLower.Logic.value,ClockwingLower.Logic.readReg,ClockwingLower.Logic.asks,
          calculate,List.getD,List.getElem?_cons_zero,List.getElem?_cons_succ,
          Option.getD,Nat.reduceAdd,Nat.sub_zero,Nat.reduceSub]
        try simp only [true_and,and_true]
        all_goals first | clockwing_comparisons | clockwing_scalar | clockwing_predicates
  | rw [bridge]
    unfold contract
    first
    | simp [truncDiv] <;> omega
    | simp only [truncDiv, true_and] <;> omega"
    };
    // The bridge is still reflexivity. Normalize the interpreter in small
    // definitional steps before conversion, so repeated register reads do
    // not force the elaborator to unfold a large term at every occurrence.
    let mut defs = String::new();
    let mut domains = vec![];
    let mut goals = vec![];
    for (i, &op) in p.code.iter().enumerate() {
        let var = match op {
            Op::Clock(j) => Some((0, j as i32, "image 128".into())),
            Op::Input(q) => Some((q.low, q.high, format!("image {}", q.at))),
            Op::Old(k) => {
                let (lo, hi) = p.state_ranges[k as usize];
                Some((lo, hi, format!("state {k}")))
            }
            _ => None,
        };
        if let Some((lo, hi, symbol)) = var {
            writeln!(defs, "  let v{i} : Int := {symbol}").unwrap();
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
            Op::Clock(_) | Op::Input(_) | Op::Old(_) => unreachable!(),
        };
        writeln!(defs, "  let v{i} : Int := {e}  -- line {}", p.lines[i]).unwrap();
        if matches!(op, Op::Binary(..) | Op::Not(..) | Op::Select(..)) {
            goals.push(format!("(-2147483648 ≤ v{i} ∧ v{i} ≤ 2147483647)"));
        }
    }
    format!(
        "{prefix}
namespace Scan
open ClockwingIR
set_option linter.unusedVariables false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192

{}

def contract (image state : Nat → Int) : Prop :=
{defs}  ({}) →
    {}

theorem bridge (image state : Nat → Int) :
    Safe program image state ↔ contract image state := by
  dsimp only [contract,program,Safe,walk,calculate,fits,List.getD,List.getElem?_cons_zero,
    List.getElem?_cons_succ,Option.getD,Nat.reduceAdd,Nat.sub_zero,Nat.reduceSub]
  rfl

theorem correct (image state : Nat → Int) : Safe program image state := by
{methods}
#print axioms shape
#print axioms bridge
#print axioms correct
end Scan
",
        listing(p),
        conjunction(domains),
        conjunction(goals)
    )
}
