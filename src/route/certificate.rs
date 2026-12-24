use super::model::{Route, Stage};
use clockwing_lang::Check;
use std::fmt::Write;

/// The standalone certificate retains each individual hop assumption.
/// Lean independently recomputes job selection and age for every residue.
pub fn lean(r: &Route, reports: &[Stage]) -> Check<String> {
    let visits = reports
        .iter()
        .enumerate()
        .map(|(i, s)| s.jobs * (i + 1) as i64)
        .sum::<i64>();
    if visits > 4096 {
        return Err("INCONCLUSIVE — Lean certificate limited to 4096 link visits".into());
    }
    let mut text = include_str!("../../proofs/Route.lean").to_owned();
    text.push_str(&include_str!("../../proofs/History.lean").replacen("import Std", "", 1));
    if r.nodes.iter().any(|n| n.program.clock().is_some()) {
        text.push_str(&clockwing_lang::lookback::history_rules());
    }
    text.push_str("\nnamespace RouteCertificate\nopen ClockwingRoute\nset_option maxHeartbeats 8000000\nset_option maxRecDepth 8192\n");
    let source = r.nodes[0].clock;
    for (i, node) in r.nodes.iter().enumerate() {
        let Some(bound) = node.clock.depth else {
            continue;
        };
        if node.program.clock().is_some() {
            text.push_str(&clockwing_lang::lookback::history_certificate(
                &node.program,
                &node.host,
                i,
            )?);
            continue;
        }
        let words = clockwing_lang::words(&node.program, &node.host)?;
        writeln!(
            text,
            r#"
def words{i} : List Nat := {words:?}
def depth{i} : Nat := {bound}
theorem lookback{i} (t : Nat)
    (dep : ClockwingHistory.Uses (ClockwingHistory.graph words{i}).writers
                               (ClockwingHistory.graph words{i}).outputs t) :
    t ≤ depth{i} :=
  ClockwingHistory.sound words{i} depth{i} (by decide) t dep
#print axioms lookback{i}"#
        )
        .unwrap();
    }
    for (i, s) in reports.iter().enumerate() {
        let n = i + 1;
        let target = r.nodes[n].clock;
        writeln!(text, "\ndef route{n} : List Hop := [").unwrap();
        for j in (0..n).rev() {
            let a = r.nodes[j].clock;
            let b = r.nodes[j + 1].clock;
            let w = r.wires[j];
            writeln!(
                text,
                "  ⟨{}, {}, {}, {}, {}, {}, {}, {}, {}⟩{}",
                a.period,
                a.phase,
                a.error,
                a.response,
                w.min,
                w.max,
                b.error,
                b.jitter,
                if b.depth.is_some() {
                    format!("{} * depth{}", b.period, j + 1)
                } else {
                    "0".to_owned()
                },
                if j == 0 { "]" } else { "," }
            )
            .unwrap();
        }
        let phase = target.phase;
        let period = target.period;
        let charge = source.error + target.error + target.response;
        let worst = s.worst_age;
        let jobs = s.jobs;
        let k = s.witness[n];
        let first = source.error;
        let last = target.error;
        let cost = target.response;
        let fresh = target.fresh;
        writeln!(
            text,
            r#"
theorem stable{n} (job : Int) :
    let x := {phase} + {period} * job
    Stable route{n} x ∧ x - origin route{n} x + {charge} ≤ {worst} := by
  exact repeat_all route{n} {phase} {period} {charge} {worst} {jobs}
    (by decide) (by unfold Valid route{n}; decide) (by decide) job

theorem attained{n} :
    let x : Int := {phase} + {period} * {k}
    x - origin route{n} x + {charge} = {worst} := by decide

theorem handoff{n} (job sample finish : Int)
    (first : origin route{n} ({phase} + {period} * job) - {first} ≤ sample)
    (last : finish ≤ {phase} + {period} * job + {last} + {cost}) :
    finish - sample ≤ {fresh} := by
  have age := physical_age route{n} ({phase} + {period} * job) {first} {last} {cost} {worst}
    (stable{n} job).2 sample finish first last
  omega

#print axioms stable{n}
#print axioms attained{n}
#print axioms handoff{n}"#
        )
        .unwrap();
        if let Some((bound, job)) = s.history {
            let source_period = source.period;
            let limit = target.history.unwrap_or(bound);
            writeln!(
                text,
                r#"
theorem history{n} (job originTime sample finish : Int)
    (dep : Depends route{n} ({phase} + {period} * job) originTime)
    (first : originTime - {source_period} * depth0 - {first} ≤ sample)
    (last : finish ≤ {phase} + {period} * job + {last} + {cost}) :
    finish - sample ≤ {bound} ∧ finish - sample ≤ {limit} := by
  have age := history_all route{n} {phase} {period} ({charge} + {source_period} * depth0)
    {bound} {jobs} (by decide) (by unfold Valid route{n}; decide) (by decide) job originTime dep
  omega

theorem oldestAt{n} :
    let x : Int := {phase} + {period} * {job}
    x - oldest route{n} x + ({charge} + {source_period} * depth0) = {bound} := by decide
#print axioms history{n}
#print axioms oldestAt{n}"#
            )
            .unwrap();
        }
    }
    text.push_str("end RouteCertificate\n");
    Ok(text)
}
