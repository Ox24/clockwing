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
        if p.functions.is_empty() {
            origin::library(
                &mut s,
                include_str!("../../proofs/Clockwing/Semantics.lean"),
            );
        }
        origin::library(&mut s, include_str!("../../proofs/Contract.lean"));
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
            let focus = if p.functions.is_empty() {
                String::new()
            } else {
                format!(
                    "
  first
  | apply sufficient
    intro image old a b
    simp only [constraints,explicitRequirement,{REDUCE}]
    all_goals clockwing_boolean
  | skip"
                )
            };
            writeln!(
                s,
                "
theorem unique : Unique {incl} Scan.program := by{focus}
  all_goals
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

/// A proof against the submitted module bytes, including functions that
/// have no entry. The solver supplies example values for initialization.
/// Lean checks them and proves every obligation for all legal arguments.
pub fn library(
    source: &str,
    mut solve: impl FnMut(String) -> Check<String>,
    mut conformance: impl FnMut(&Program) -> Check<()>,
) -> Check<(String, String)> {
    let programs = crate::compiler::definitions(source)?;
    let ir = include_str!("../../proofs/IR.lean");
    let mut s = format!("{}{ir}", crate::vc::TACTICS);
    origin::prelude(&mut s, false);
    for text in [
        include_str!("../../proofs/Clockwing/Semantics.lean"),
        include_str!("../../proofs/Intervals.lean"),
        include_str!("../../proofs/Contract.lean"),
        include_str!("../../proofs/Library.lean"),
    ] {
        origin::library(&mut s, text);
    }
    s.push_str(
        "
namespace LibraryProof
open ClockwingFront ClockwingContract ClockwingIR ClockwingLower.Logic
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 50000
set_option Elab.async false
",
    );
    origin::bytes(&mut s, "source", source.as_bytes());
    let mut summary = String::new();
    let mut names = vec![];
    for (i, p) in programs.iter().enumerate() {
        conformance(p).map_err(|why| {
            if why.contains("counterexample ·") {
                why
            } else {
                format!("{} · {why}", p.name)
            }
        })?;
        let initial = super::symbolic::initial_witness(p, &mut solve)?;
        writeln!(s, "namespace Definition{i}").unwrap();
        let body = crate::vc::build(p, false);
        s.push_str(
            body.strip_prefix(ir)
                .ok_or("internal error assembling functional proof")?,
        );
        origin::image(&mut s, p);
        values(&mut s, p, &initial, "arg", "image");
        values(&mut s, p, &initial, "old", "old");
        writeln!(
            s,
            "
theorem first : seeded old Scan.program ∧ domain arg old 0 [] Scan.program := by decide +kernel
theorem sound : Functions.Sound expected :=
  ⟨isolation expected (by decide +kernel),Scan.layout,Scan.correct,arg,old,first⟩
#print axioms sound
end Definition{i}"
        )
        .unwrap();
        names.push(format!("Definition{i}.expected"));
        writeln!(
            summary,
            "{} · operations {} · persistent cells {}",
            p.name,
            p.code.len(),
            p.states.len()
        )
        .unwrap();
    }
    writeln!(
        s,
        "
theorem expanded : Functions.units source = some [{}] := by decide +kernel
theorem verified : Functions.Checked source := by
  refine ⟨_,expanded,by simp,?_⟩
  intro i mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem",
        names.join(", ")
    )
    .unwrap();
    for i in 0..programs.len() - 1 {
        writeln!(
            s,
            "  rcases mem with eq | mem\n  · subst i\n    exact Definition{i}.sound"
        )
        .unwrap();
    }
    writeln!(
        s,
        "  subst i
  exact Definition{}.sound
#print axioms expanded
#print axioms verified
end LibraryProof",
        programs.len() - 1
    )
    .unwrap();
    Ok((s, summary))
}
