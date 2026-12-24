//! Tie each declared block to concrete instructions in Instance.program.
//! Only numeric literals and fixed strings enter the certificate.
use crate::{compiler::Kind, Profile, Program};
use std::fmt::Write;

pub(super) fn append(s: &mut String, p: &Program, h: &Profile, c: i64, shared: bool) {
    let Some(j) = p.clock() else { return };
    let period = p.period;
    if !shared {
        s.push_str(&include_str!("../../proofs/Timer.lean").replacen("import Std", "", 1));
        s.push_str(&include_str!("../../proofs/Templates.lean").replacen("import IR", "", 1));
        s.push_str(include_str!("../../proofs/Blocks.inc"));
    }
    writeln!(
        s,
        "
namespace BlocksInstance
open ClockwingIR ClockwingBlocks ClockwingTimer
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
theorem clock : Instance.program.head? = some (.clock {j}) ∧
    {} ≤ {j} ∧ {j} < {} ∧ {} ≤ {period} := by decide
#print axioms clock",
        h.jitter, p.deadline, p.deadline
    )
    .unwrap();

    for (i, block) in p.blocks.iter().enumerate() {
        let (b, x, a, output) = (block.first_slot, block.source, block.cell, block.output);
        match block.kind {
            Kind::Delay {
                duration: d,
                cap: q,
            } => {
                let latency = block.latency(period, h.jitter).unwrap();
                let (t, r, first) = (h.jitter, latency.jobs, latency.first);
                let peak = latency.span + c;
                let bound = block.within.map(i64::from).unwrap_or(peak);
                let top = crate::timing::duration_limit(period, t, c, bound as u32);
                writeln!(s, "
def slice{i} := (Instance.program.drop {b}).take 20
theorem shape{i} : slice{i} = delayTemplate {b} {x} {a} {period} {j} {d} {q} ∧
    0 < {x} ∧ {x} < {b} ∧ {output} = {b}+13 ∧ {a}+1 < 14 ∧
    0 < {d} ∧ 0 < {q} ∧ ({q}-1)*{period} < {d}+{j} ∧ {d}+{j} ≤ {q}*{period} ∧
    {q}*{period}+{j} ≤ 2147483647 ∧ {q}+1 ≤ 2147483647 := by decide

theorem transfer{i} (st : Nat → Int) (rs : List Int) (m : Memory) (v : Bool) (u : Nat)
    (n : st {a} = m.count) (first : st ({a}+1) = m.first)
    (input : readSlot rs {b} {x} = bit v) (offset : readSlot rs {b} 0 = u) :
    delayValues slice{i} {b} st rs = decision {period} {d} {q} m v u := by
  have bridge : delayValues slice{i} {b} st rs =
      delayExpr {period} {d} {q} (st {a}) (st ({a}+1)) (readSlot rs {b} {x}) (readSlot rs {b} 0) := by
    rw [shape{i}.1]
    rfl
  rw [bridge, n, first, input, offset, delay_arithmetic]

theorem history{i} (es : List Event) (ok : ∀ e ∈ es, admissible {j} e) :
    boundedRun {period} {d} {q} (clip {q} zero) es = exactRun {period} {d} zero es :=
  ClockwingTimer.trace {period} {d} {j} {q} zero es (by decide) (by decide) (by decide) ok

theorem smaller{i} (r : Nat) (small : r < {q}) :
    let m : Memory := ⟨{q}, {j}⟩
    view {period} {d} m (.sample true 0) = true ∧
    view {period} {d} (clip r m) (.sample true 0) = false :=
  ClockwingTimer.minimal {period} {d} {j} {q} r (by decide) (by decide) (by omega)

#print axioms history{i}
#print axioms smaller{i}

theorem first{i} (u : Nat → Nat) (ok : streamOK {t} u) :
    ∃ n, n ≤ {r} ∧ earliest {period} {d} u n :=
  has_first {period} {d} u {r} (limit {period} {d} {t} {r} u ok (by decide))

theorem response{i} (u : Nat → Nat) (n work : Nat)
    (ok : streamOK {t} u) (hit : earliest {period} {d} u n) (cost : work ≤ {c}) :
    n*{period}+u n+work ≤ u 0+{peak} ∧ {peak} ≤ {bound} := by
  have h := reaction {period} {d} {t} {r} {c} (by decide) (by decide)
    (by decide) (by decide) u ok n work hit cost
  exact ⟨h, by decide⟩

theorem monitored{i} (u : Nat → Nat) (n age elapsed remaining : Nat)
    (ok : streamOK {t} u) (hit : earliest {period} {d} u n)
    (pass : passes {t} {c} {} {} {} age (u n) elapsed) (reserve : remaining ≤ {}) :
    elapsed+remaining ≤ {} ∧ age+elapsed+remaining-u n ≤ {} ∧
    n*{period}+elapsed+remaining ≤ u 0 + {peak} :=
  monitored {period} {d} {t} {r} {c} _ _ _ _ _ _ (by decide) (by decide)
    (by decide) (by decide) u ok n hit pass reserve

theorem attained{i} :
    let u := extreme {period} {d} {t} {r}
    u 0 = {first} ∧ streamOK {t} u ∧ earliest {period} {d} u {r} ∧
    {r}*{period}+u {r}+{c} = u 0 + {peak} :=
  ⟨by decide, sharp {period} {d} {t} {r} {c} (by decide) (by decide) (by decide) (by decide)⟩
theorem duration{i} (target rounds : Nat)
    (pos : 0 < target) (hq : 0 < rounds)
    (earlier : (rounds-1)*{period} < target+{t})
    (enough : target+{t} ≤ rounds*{period}) :
    window {period} target {t} rounds + {c} ≤ {bound} ↔ target ≤ {top} := by
  have inv := inverse {period} target {t} rounds {c} {bound} pos hq (by decide) earlier enough
  rw [show durationLimit {period} {t} {c} {bound} = {top} by decide] at inv
  exact inv
#print axioms duration{i}
#print axioms first{i}
#print axioms response{i}
#print axioms monitored{i}
#print axioms attained{i}",p.deadline,p.fresh,h.commit,h.commit,p.deadline,p.fresh).unwrap();
            }
            Kind::Rise | Kind::Fall => {
                let rising = block.kind == Kind::Rise;
                writeln!(
                    s,
                    "
def slice{i} := (Instance.program.drop {b}).take 4
theorem shape{i} : slice{i} = edgeTemplate {rising} {b} {x} {a} ∧
    0 < {x} ∧ {x} < {b} ∧ {output} = {b}+2 ∧ {a} < 14 := by decide

theorem transfer{i} (st : Nat → Int) (rs : List Int) (old now : Bool)
    (previous : st {a} = bit old) (input : readSlot rs {b} {x} = bit now) :
    edgeValues slice{i} {b} st rs =
      (bit (if {rising} then now && !old else old && !now), bit now) := by
  have bridge : edgeValues slice{i} {b} st rs =
      edgeExpr {rising} (st {a}) (readSlot rs {b} {x}) := by
    rw [shape{i}.1]
    rfl
  rw [bridge, previous, input, edge_arithmetic]"
                )
                .unwrap();
            }
        }
        writeln!(s, "#print axioms shape{i}\n#print axioms transfer{i}").unwrap();
    }
    s.push_str("end BlocksInstance\n");
}
