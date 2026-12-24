use super::Domain;
use crate::{
    core::{io::Wire, Op},
    Check,
};
use std::fmt::Write;

pub const OBLIGATIONS: &[&str] = &[
    "listing",
    "bound",
    "oldest",
    "handoff",
    "mapping",
    "exclusive",
    "marker",
    "readback",
    "staged",
    "band",
    "configured",
    "maximum",
    "arrival",
    "latched",
    "lost",
];

fn lane(at: u8, addr: u16, wire: Wire, source: u8) -> String {
    let (shift, bits) = match wire {
        Wire::Bit(i) => (i, 1),
        Wire::I16 => (0, 16),
        Wire::I32 => (0, 32),
    };
    format!("⟨{at}, {addr}, {shift}, {bits}, {source}⟩")
}

impl Domain<'_> {
    pub fn lean(&self) -> Check<String> {
        self.timing.require()?;
        let mut s = crate::lean(self.p, self.h)?;
        s.push_str(&include_str!("../../proofs/Latch.lean").replacen("import Std", "", 1));
        s.push_str(&include_str!("../../proofs/Domain.lean").replacen("import IR", "", 1));
        s.push_str(&include_str!("../../proofs/Reading.lean").replacen("import Std", "", 1));
        s.push_str(&include_str!("../../proofs/Register.lean").replacen("import Std", "", 1));
        let mark = self.marker.map_or(String::new(), |(addr, bit)| {
            lane(128, addr, Wire::Bit(bit), 0)
        });
        let ins = self
            .p
            .inputs
            .iter()
            .zip(&self.inputs)
            .map(|((_, q), f)| lane(q.at, f.offset, f.wire, f.source))
            .collect::<Vec<_>>()
            .join(",\n  ");
        let mut outs = Vec::new();
        for op in &self.p.code {
            if let Op::Write(q, _) = op {
                let d = self
                    .outputs
                    .iter()
                    .find(|f| f.logical == q.at)
                    .ok_or("missing output lane")?;
                outs.push(lane(q.at, d.offset, d.wire, 0));
            }
        }
        let outs = outs.join(",\n  ");
        let t = self.timing;
        let (period, phase, r, earliest, latest, setup, hold, due, min_sample, fresh, target, u) = (
            t.period,
            t.phase,
            t.response,
            t.early,
            t.late,
            t.setup,
            t.hold,
            t.due,
            t.oldest,
            t.age,
            t.target,
            t.uncertainty,
        );
        let (lo, hi) = t.band();
        let (center, tolerance, ceiling) = (t.center(), t.tolerance(), t.ceiling());
        let (n, deadline, local_age) = (self.p.code.len(), self.p.deadline, self.p.fresh);
        let (width, links) = (self.width, self.h.links.len());
        let (jitter, step, fixed, commit, skew) = (
            self.h.jitter,
            self.h.step,
            self.h.fixed,
            self.h.commit,
            self.h.skew,
        );
        let work = r - i64::from(jitter);
        let prep = self.prep;
        let source = if links == 0 {
            "plan.oldest = plan.phase".to_string()
        } else {
            format!(
                "(∀ link ∈ Instance.links, plan.oldest ≤ link.epoch - {skew}) ∧
    (∃ link ∈ Instance.links, plan.oldest = link.epoch - {skew}) ∧
    Instance.links.length = {links}"
            )
        };
        writeln!(s,"
namespace Device
open ClockwingLatch ClockwingDomain
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
def plan : Plan := ⟨{period}, {phase}, {r}, {earliest}, {latest}, {setup}, {hold}, {due}, ({min_sample}), {fresh}⟩
def reads : List Lane := [
  {ins}]
def ports : List Lane := [
  {outs}]
def mark : List Lane := [{mark}]
def writes := ports ++ mark

theorem listing :
    Instance.objectWords = ClockwingIR.encode plan.period.toNat plan.phase.toNat
      {deadline} {local_age} {commit} {jitter} {work} Instance.program :=
  Instance.image_matches

theorem bound (xs : List Nat) (len : xs.length ≤ Instance.program.length)
    (prices : ∀ a ∈ xs, a ≤ {step}) :
    {jitter} + {fixed} + xs.sum + {commit} ≤ plan.response.toNat :=
  Clockwing.response xs {n} {step} {jitter} {fixed} {commit} {r}
    (by rw [Instance.shape.2] at len; exact len) prices (by decide)

theorem handoff (release read gate sent : Nat) (a : release ≤ read) (b : read ≤ gate)
    (j : ClockwingReading.up (read-release) ≤ {jitter})
    (w : ClockwingReading.up (gate-read) ≤ {prep})
    (g : gate ≤ sent) (endTime : sent ≤ gate + 1000 * {commit}) :
    release ≤ sent ∧ sent ≤ release + 1000 * plan.response.toNat :=
  ClockwingReading.handoff release read gate sent {jitter} {prep} {commit} a b j w g endTime

theorem oldest : {source} := by decide
theorem mapping : Covered {width} {links} Instance.program reads ports = true := by decide
theorem marker : mark.length ≤ 1 ∧ ∀ a ∈ mark,
    a.logical = 128 ∧ a.shift < 8 ∧ a.size = 1 ∧ a.stop ≤ 8*{width} := by decide
theorem exclusive : (reads ++ writes).Pairwise Separate := by decide

theorem readback (base logical : Nat → Bool) (a : Lane) (i : Nat)
    (ha : a ∈ reads) (own : Own a i) :
    patch writes base logical i = base i :=
  inputs_preserved reads writes base logical i exclusive a ha own

theorem staged (base logical : Nat → Bool) (a : Lane) (i : Nat)
    (ha : a ∈ writes) (own : Own a i) :
    patch writes base logical i = logical (8 * a.logical + (i-a.start)) :=
  mapped writes base logical i (List.pairwise_append.mp exclusive).2.1 a ha own

theorem sound : Sound plan := by unfold Sound; decide

theorem band (t : Int) :
    Protects plan t {u} ↔ {lo} ≤ t ∧ t ≤ {hi} := by
  rw [ClockwingLatch.exact _ _ _ sound (by decide)]
  have l : first plan + {u} = {lo} := by decide
  have h : last plan - {u} = {hi} := by decide
  omega

theorem configured : Protects plan {target} {u} := (band _).mpr (by decide)

theorem maximum :
    Protects plan {center} {tolerance} ∧
    (∀ e : Int, 0 ≤ e → ((∃ t, Protects plan t e) ↔ e ≤ {tolerance})) ∧
    (∀ w : Int, 0 ≤ w → ((∃ t, Protects {{plan with response := w}} t {u}) ↔ w ≤ {ceiling})) := by
  refine ⟨(ClockwingLatch.exact _ _ _ sound (by decide)).mpr (by decide), ?_, ?_⟩
  · intro e he
    rw [feasible _ _ sound he, show tolerance plan = {tolerance} by decide]
  · intro w hw
    rw [inverse _ _ _ sound hw (by decide), show ceiling plan {u} = {ceiling} by decide]

theorem arrival (s : Stream) (valid : Valid plan s {target} {u}) (j k : Nat) :
    Selected plan s j k ↔ Latest s j k :=
  association plan s {target} {u} sound (by decide) configured valid j k

theorem latched (s : Stream) (valid : Valid plan s {target} {u}) (k : Nat)
    (sent : s.delivered k) :
    Selected plan s k k ∧
    s.latch k - (base plan s k + {phase} * 1000) ≤ {due} * 1000 ∧
    0 ≤ s.latch k - s.sample k ∧ s.latch k - s.sample k ≤ {fresh} * 1000 :=
  ⟨(arrival s valid k k).mpr ⟨sent, Nat.le_refl _, fun _ _ h => h⟩,
    service plan s {target} {u} sound (by decide) configured valid k sent⟩

theorem lost (s : Stream) (valid : Valid plan s {target} {u}) (j k : Nat)
    (sel : Selected plan s j k) :
    s.latch k - s.sample j ≤ ({fresh} + ((k : Int) - (j : Int)) * {period}) * 1000 :=
  retained plan s {target} {u} sound (by decide) configured valid j k sel
").unwrap();
        if let Some((offset, bit)) = self.marker {
            let at = u32::from(offset) * 8 + u32::from(bit);
            writeln!(
                s,
                "
/-- Extend the logical image outside its 1024 bits with the expected parity. -/
def marked (logical : Nat → Bool) (job : Nat) (i : Nat) :=
  if i = 1024 then decide (job % 2 = 1) else logical i

theorem mark_value (base logical : Nat → Bool) (job : Nat) :
    patch writes base (marked logical job) {at} = decide (job % 2 = 1) := by
  rw [staged base _ ⟨128,{offset},{bit},1,0⟩ {at} (by decide) (by decide)]
  rfl

theorem check_history (prior : Bool) (old : Nat) (issued : List Nat) (ok : List Bool)
    (len : ok.length = issued.length) :
    ClockwingRegister.seen (old,prior) (ClockwingRegister.mark prior issued) ok =
      ClockwingRegister.mark prior issued ↔ ok = List.replicate issued.length true :=
  ClockwingRegister.detects old prior issued ok len
#print axioms mark_value
#print axioms check_history"
            )
            .unwrap();
        }
        for (i, d) in self.delays.iter().enumerate() {
            let duration = d.duration_us;
            let source = d.source;
            let slot = d.result;
            writeln!(
                s,
                "
theorem timer{i} : (Instance.program[{slot}]?).map (fun op => match op with
    | .binary .and x _ => x
    | _ => 0) = some {source} ∧ 0 < {source} ∧ {source} < {slot} ∧ 0 < {duration} := by decide
#print axioms timer{i}"
            )
            .unwrap();
            if let Some(budget) = d.within_us {
                writeln!(
                    s,
                    "
theorem response{i} (first : Nat) (before after : List ClockwingReading.Sample)
    (hit : ClockwingReading.Sample)
    (pass : ClockwingReading.check {duration} (some {budget}) first false
      (before ++ hit::after) = true)
    (miss : ∀ s ∈ before, s.read < first + 1000*{duration})
    (qualified : first + 1000*{duration} ≤ hit.read) :
    hit.due = true ∧ first + 1000*{duration} ≤ hit.actual ∧ hit.actual ≤ first + 1000*{budget} :=
  ClockwingReading.guarded_run {duration} {budget} first before after hit (by decide)
    pass miss qualified
#print axioms response{i}"
                )
                .unwrap();
            }
        }
        for name in OBLIGATIONS {
            writeln!(s, "#print axioms {name}").unwrap();
        }
        s.push_str("end Device\n");
        Ok(s)
    }
}
