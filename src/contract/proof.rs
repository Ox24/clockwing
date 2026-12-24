//! Produce a standalone theorem. Only literal bytes, checked register
//! descriptions and integer witnesses enter the generated Lean source.
use super::*;
use crate::refine::origin;

fn values(s: &mut String, p: &Program, r: &[i32], name: &str, kind: &str) {
    writeln!(s, "def {name} : Values := fun _i =>").unwrap();
    for (i, &op) in p.code.iter().enumerate() {
        let key = match (kind, op) {
            ("image", Op::Input(q)) => q.at as usize,
            ("image", Op::Clock(_)) => 128,
            ("old", Op::Old(k)) => k as usize,
            ("writer", Op::Write(..) | Op::Next(..)) => i,
            _ => continue,
        };
        writeln!(s, "  if _i = {key} then {} else", r[i]).unwrap();
    }
    s.push_str("  0\n");
}

const REDUCE:&str="Scan.program, seeded, domain, permits, computed, Different, agree, observed,
    writer, value, readReg, asks, promises, calculate, List.getD,
    List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD,
    Nat.reduceAdd,Nat.sub_zero,Nat.reduceSub,true_and,and_true,if_true, Bool.false_eq_true, if_false";

impl Analysis<'_> {
    pub fn lean(&self, source: &str) -> String {
        let p = self.program;
        let incl = self.scope == Scope::Transition;
        let mut s = crate::vc(p);
        origin::prelude(&mut s, false);
        for module in [
            include_str!("../../proofs/Clockwing/Semantics.lean"),
            include_str!("../../proofs/Contract.lean"),
        ] {
            origin::library(&mut s, module);
        }
        s.push_str(
            "
namespace Determinacy
open ClockwingFront ClockwingContract ClockwingIR ClockwingLower.Logic
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 50000
set_option Elab.async false
",
        );
        origin::bytes(&mut s, "source", source.as_bytes());
        origin::image(&mut s, p);
        values(&mut s, p, &self.initial, "initialInput", "image");
        values(&mut s, p, &self.initial, "initialOld", "old");
        writeln!(s,"
theorem parsed : ClockwingFront.read source = some expected := by decide +kernel
theorem initial : seeded initialOld Scan.program ∧ domain initialInput initialOld 0 [] Scan.program := by
  decide +kernel
theorem valid : Valid source expected :=
  ⟨parsed,isolation expected (by decide +kernel),Scan.layout,Scan.correct,
    initialInput,initialOld,initial⟩
#print axioms parsed
#print axioms initial
#print axioms valid").unwrap();
        if let Some(pair) = &self.different {
            values(&mut s, p, &pair.context, "inputs", "image");
            values(&mut s, p, &pair.context, "previous", "old");
            values(&mut s, p, &pair.actual, "chosen", "writer");
            values(&mut s, p, &pair.alternative, "other", "writer");
            if seeded(p, &pair.context) {
                writeln!(
                    s,
                    "
theorem at_initial_state : seeded previous Scan.program := by
  decide +kernel
#print axioms at_initial_state"
                )
                .unwrap();
            }
            writeln!(
                s,
                "
theorem witness : Open source {incl} inputs previous chosen other := by
  refine ⟨expected,valid,?_⟩
  change computed inputs previous chosen 0 [] Scan.program ∧
    Different {incl} Scan.program inputs previous chosen other
  decide +kernel

theorem alternatives : ¬ Decided source {incl} :=
  no_agreement source {incl} _ _ _ _ witness
#print axioms witness
#print axioms alternatives"
            )
            .unwrap();
        } else {
            writeln!(
                s,
                "
theorem unique : Unique {incl} Scan.program := by
  intro image old a b
  simp only [{REDUCE}]
  all_goals first | simp [truncDiv,fits] <;> omega | simp only [truncDiv,fits] <;> omega

theorem determined : Decided source {incl} :=
  decided source {incl} expected valid unique
#print axioms unique
#print axioms determined"
            )
            .unwrap();
        }
        s.push_str("end Determinacy\n");
        s
    }
}
