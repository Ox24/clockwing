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
    payloads, project, Nat.reduceBEq, writer, value, readReg, asks, promises, calculate, List.getD,
    List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD,
    Nat.reduceAdd,Nat.sub_zero,Nat.reduceSub,true_and,and_true,if_true, Bool.false_eq_true, if_false";

impl Analysis<'_> {
    pub fn lean(&self, source: &str) -> String {
        let p = self.program;
        let incl = self.scope.include_state();
        let packed = self.scope.packed();
        let view = if packed { "[]" } else { "payloads" };
        let mut s = crate::vc(p);
        origin::prelude(&mut s, false);
        if p.functions.is_empty() {
            origin::library(
                &mut s,
                include_str!("../../proofs/Clockwing/Semantics.lean"),
            );
        }
        origin::library(&mut s, include_str!("../../proofs/Contract.lean"));
        origin::library(&mut s, include_str!("../../proofs/Projection.lean"));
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
#print axioms valid

def shape : View := View.proposal {incl} {view} Scan.program
theorem interpretation : View.Represents source {incl} {packed} shape :=
  View.represents source {incl} {packed} expected shape parsed (by decide +kernel)
#print axioms interpretation").unwrap();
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
theorem witness : Open source {incl} {packed} inputs previous chosen other := by
  refine ⟨expected,valid,?_⟩
  change computed inputs previous chosen 0 [] Scan.program ∧
    Different {incl} {view} Scan.program inputs previous chosen other
  decide +kernel

theorem alternatives : ¬ Decided source {incl} {packed} :=
  no_agreement source {incl} {packed} _ _ _ _ witness
#print axioms witness
#print axioms alternatives

theorem values : ¬ View.Determines source shape :=
  fun h => alternatives ((View.corresponds interpretation).mpr h)
#print axioms values"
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
    all_goals first | (simp only [masked]; first | clockwing_choices | clockwing_boolean) | clockwing_boolean
  | skip"
                )
            };
            writeln!(
                s,
                "
theorem unique : Unique {incl} {view} Scan.program := by{focus}
  all_goals
    intro image old a b
    simp only [masked,{REDUCE}]
    all_goals first | simp [truncDiv,fits] <;> omega | simp only [truncDiv,fits] <;> omega

theorem determined : Decided source {incl} {packed} :=
  decided source {incl} {packed} expected valid unique
#print axioms unique
#print axioms determined

theorem values : View.Determines source shape :=
  (View.corresponds interpretation).mp determined
#print axioms values"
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
    solve: impl FnMut(String) -> Check<String>,
    conformance: impl FnMut(&Program) -> Check<()>,
) -> Check<(String, String)> {
    let programs = crate::compiler::definitions(source)?;
    let (body, summary) = library_body(source, &programs, None, solve, conformance)?;
    let mut s = library_prelude();
    s.push_str(&body);
    Ok((s, summary))
}

fn library_prelude() -> String {
    let ir = include_str!("../../proofs/IR.lean");
    let mut s = format!("{}{ir}", crate::vc::TACTICS);
    origin::prelude(&mut s, false);
    for text in [
        include_str!("../../proofs/Clockwing/Semantics.lean"),
        include_str!("../../proofs/Intervals.lean"),
        include_str!("../../proofs/Contract.lean"),
        include_str!("../../proofs/Library.lean"),
        include_str!("../../proofs/Retention.lean"),
        include_str!("../../proofs/Invariants.lean"),
        include_str!("../../proofs/Failures.lean"),
        include_str!("../../proofs/Sharing.lean"),
    ] {
        origin::library(&mut s, text);
    }
    s
}

impl Group<'_> {
    /// Build a self-contained proposal. The checker will only see our
    /// generated text, never user-supplied Lean commands or imports.
    pub fn proof(
        &self,
        mut solve: impl FnMut(String) -> Check<String>,
        mut conformance: impl FnMut(usize, &Program) -> Check<()>,
    ) -> Check<String> {
        let mode = if self.fresh { "fresh" } else { "reuse" };
        let mut s = format!(
            "-- Clockwing {} grouped library proof 1 {mode}\n",
            env!("CARGO_PKG_VERSION")
        );
        s.push_str(&library_prelude());
        origin::library(&mut s, include_str!("../../proofs/Reuse.lean"));
        if self
            .items
            .iter()
            .any(|d| matches!(d.source, LibrarySource::Project(_)))
        {
            origin::library(&mut s, include_str!("../../proofs/Project.lean"));
        }
        for (index, item) in self.items.iter().enumerate() {
            let number = index + 1;
            writeln!(s, "\nnamespace GroupProof.Document{number}").unwrap();
            let (body, _) = library_body(
                item.source.text(),
                &item.library.programs,
                item.link.as_ref(),
                &mut solve,
                |p| conformance(index, p),
            )
            .map_err(|why| format!("document {number} · {why}"))?;
            s.push_str(&body);
            if let LibrarySource::Project(project) = item.source {
                s = project.append_certificate(s, crate::project::Claim::Library);
            }
            writeln!(s, "\nend GroupProof.Document{number}").unwrap();
        }
        Ok(s)
    }
}

fn library_body(
    source: &str,
    programs: &[Program],
    link: Option<&super::group::Link>,
    mut solve: impl FnMut(String) -> Check<String>,
    mut conformance: impl FnMut(&Program) -> Check<()>,
) -> Check<(String, String)> {
    let ir = include_str!("../../proofs/IR.lean");
    let mut s = String::new();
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
        if let Some(l) = link.filter(|l| l.rows.contains(&i)) {
            writeln!(
                s,
                "namespace Definition{i}
def expected : ClockwingFront.Image :=
  GroupProof.Document{}.LibraryProof.Definition{i}.expected
end Definition{i}",
                l.from + 1
            )
            .unwrap();
        } else {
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
        }
        names.push(format!("Definition{i}.expected"));
        writeln!(
            summary,
            "{} · operations {} · persistent cells {}",
            p.name,
            p.code.len(),
            p.states.len()
        )
        .unwrap();
        if p.reused > 0 {
            writeln!(
                summary,
                "  shared values · {} requested · {} reused (LibraryProof.sharing)",
                p.code.len() + p.reused,
                p.reused
            )
            .unwrap();
        }
        if !p.invariants.is_empty() {
            writeln!(summary,"  state invariants {} · initialized, preserved on commit and restored on reset (LibraryProof.invariants)", p.invariants.len()).unwrap();
        }
        if let Some(depth) = p.functions.first().and_then(|f| f.history) {
            let calls = if depth == 0 { "call" } else { "calls" };
            writeln!(summary,"  history {depth} · equal arguments over {} consecutive successful {calls} determine the final result fields (LibraryProof.retained)",depth+1).unwrap();
        }
    }
    writeln!(
        s,
        "
theorem expanded : Functions.units source = some [{}] := by decide +kernel",
        names.join(", ")
    )
    .unwrap();
    if let Some(l) = link {
        let prior = format!("GroupProof.Document{}.LibraryProof", l.from + 1);
        writeln!(
            s,
            "theorem reused : ClockwingReuse.Certified {prior}.source source {} {} {:?} :=
  ClockwingReuse.certified {prior}.verified {prior}.expanded expanded (by decide +kernel)
#print axioms reused",
            l.tokens, l.count, l.rows
        )
        .unwrap();
    }
    s.push_str(
        "theorem verified : Functions.Checked source := by
  refine ⟨_,expanded,by simp,?_⟩
  intro i mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem\n",
    );
    let justify = |i: usize| {
        if link.is_some_and(|l| l.rows.contains(&i)) {
            format!("ClockwingReuse.transfer (k := {i}) reused expanded (by decide +kernel) rfl")
        } else {
            format!("Definition{i}.sound")
        }
    };
    for i in 0..programs.len() - 1 {
        writeln!(
            s,
            "  rcases mem with eq | mem\n  · subst i\n    exact {}",
            justify(i)
        )
        .unwrap();
    }
    writeln!(
        s,
        "  subst i
  exact {}
theorem retained : ClockwingHorizon.Certified source := ClockwingHorizon.certified verified
theorem invariants : ClockwingState.Certified source :=
  ClockwingState.certified expanded (by decide +kernel) verified
theorem sharing : ClockwingSharing.Certified source :=
  ClockwingSharing.certified expanded (by decide +kernel) verified
theorem slots : (Functions.expandedUnits source).map (fun ps => ps.map Functions.Expansion.numbers) =
    some {:?} := by decide +kernel
#print axioms slots
#print axioms sharing
#print axioms expanded
#print axioms verified
#print axioms retained
#print axioms invariants
end LibraryProof",
        justify(programs.len() - 1), programs.iter().map(Program::slot_map).collect::<Vec<_>>()
    )
    .unwrap();
    Ok((s, summary))
}

/// The claim names one function and one instruction. The independent
/// definition of Reproduces binds both files, the successful prefix, the
/// final admissible call and the exact first broken obligation.
pub fn refutation(source: &str, suite: &str) -> Check<(String, crate::FailingTest)> {
    let finding = crate::failing_test(source, suite)?;
    let mut s = String::from(include_str!("../../proofs/IR.lean"));
    origin::prelude(&mut s, false);
    for text in [
        include_str!("../../proofs/Clockwing/Semantics.lean"),
        include_str!("../../proofs/Contract.lean"),
        include_str!("../../proofs/Library.lean"),
        include_str!("../../proofs/LibraryReview.lean"),
        include_str!("../../proofs/Failures.lean"),
        include_str!("../../proofs/Counterexample.lean"),
    ] {
        origin::library(&mut s, text);
    }
    s.push_str(
        "
namespace CaseProof
open ClockwingFront ClockwingCase
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 50000
set_option Elab.async false
",
    );
    origin::bytes(&mut s, "source", source.as_bytes());
    origin::bytes(&mut s, "suite", suite.as_bytes());
    writeln!(
        s,
        "
def target := packWord {:?}
def slot : Nat := {}
theorem reproduced : Reproduces source suite target slot := sound (by decide +kernel)
theorem refuted : ¬ Functions.Checked source := refutes reproduced
#print axioms reproduced
#print axioms refuted
end CaseProof",
        finding.name.as_bytes(),
        finding.slot
    )
    .unwrap();
    Ok((s, finding))
}
