//! Standalone artifacts use only the Lean distribution. The generic prefix is identical for
//! every program, so batch checking can share it without trusting object files.
use super::{Bounds, Offer, MAX_BINARY};
use crate::{analyze, Check, Profile, Program};
use std::fmt::Write;

const IR: &str = include_str!("../../proofs/IR.lean");
const MODULES: &[&str] = &[
    include_str!("../../proofs/Trace.lean"),
    include_str!("../../proofs/Wasm.lean"),
    include_str!("../../proofs/Clockwing/Bytes.lean"),
    include_str!("../../proofs/Clockwing/Memory.lean"),
    include_str!("../../proofs/Clockwing/Stores.lean"),
    include_str!("../../proofs/Clockwing/Terms.lean"),
    include_str!("../../proofs/Clockwing/Stack.lean"),
    include_str!("../../proofs/Clockwing/Expressions.lean"),
    include_str!("../../proofs/Clockwing/Commands.lean"),
    include_str!("../../proofs/Clockwing/Arithmetic.lean"),
    include_str!("../../proofs/Clockwing/Model.lean"),
    include_str!("../../proofs/Clockwing/Scratch.lean"),
    include_str!("../../proofs/Clockwing/Begin.lean"),
    include_str!("../../proofs/Clockwing/MathLower.lean"),
    include_str!("../../proofs/Clockwing/Continuity.lean"),
    include_str!("../../proofs/Clockwing/ScanLower.lean"),
    include_str!("../../proofs/Clockwing/Finish.lean"),
    include_str!("../../proofs/Clockwing/Publish.lean"),
    include_str!("../../proofs/Clockwing/Access.lean"),
    include_str!("../../proofs/Clockwing/Refinement.lean"),
    include_str!("../../proofs/Clockwing/Binary.lean"),
    include_str!("../../proofs/Clockwing/Semantics.lean"),
    include_str!("../../proofs/Intervals.lean"),
    include_str!("../../proofs/Clockwing/Logic.lean"),
    include_str!("../../proofs/Clockwing/Bits.lean"),
    include_str!("../../proofs/Clockwing/IntegerOps.lean"),
    include_str!("../../proofs/Clockwing/Step.lean"),
    include_str!("../../proofs/Clockwing/Source.lean"),
    include_str!("../../proofs/Clockwing/Meter.lean"),
    include_str!("../../proofs/Clockwing/FinishCost.lean"),
    include_str!("../../proofs/Clockwing/Aborts.lean"),
    include_str!("../../proofs/Clockwing/Coupled.lean"),
    include_str!("../../proofs/Clockwing/Sharp.lean"),
    include_str!("../../proofs/Clockwing/Converse.lean"),
    include_str!("../../proofs/Clockwing/Ranges.lean"),
    include_str!("../../proofs/Clockwing/Preserve.lean"),
    include_str!("../../proofs/Clockwing/Invariant.lean"),
    include_str!("../../proofs/Clockwing/Normalize.lean"),
    include_str!("../../proofs/Clockwing/Decode.lean"),
    include_str!("../../proofs/Clockwing/Artifact.lean"),
    include_str!("../../proofs/Clockwing/Transfer.lean"),
    include_str!("../../proofs/Clockwing/Price.lean"),
    include_str!("../../proofs/Clockwing/Cut.lean"),
    include_str!("../../proofs/Clockwing/Split.lean"),
    include_str!("../../proofs/Clockwing/Admission.lean"),
    include_str!("../../proofs/Clockwing/Service.lean"),
    include_str!("../../proofs/Clockwing/Peak.lean"),
];

fn library() -> String {
    let mut out = String::with_capacity(IR.len() + MODULES.iter().map(|s| s.len()).sum::<usize>());
    out.push_str(crate::vc::TACTICS);
    out.push_str(IR);
    for source in MODULES {
        out.push_str("\nsection\n");
        for line in source.lines() {
            if !line.starts_with("import ") && !line.starts_with("#print axioms ") {
                out.push_str(line);
                out.push('\n');
            }
        }
        out.push_str("end\n");
    }
    out
}

/// The supplied bytes, including any corrupt byte, are the literal claim.
/// User names, comments and paths never appear as executable Lean input.
pub fn certificate(p: &Program, h: &Profile, bytes: &[u8]) -> Check<String> {
    script(p, h, bytes, false)
}

pub(super) fn script(p: &Program, h: &Profile, bytes: &[u8], with_source: bool) -> Check<String> {
    if bytes.is_empty() || bytes.len() > MAX_BINARY {
        return Err("supply a nonempty direct WebAssembly file of at most 64 KiB".into());
    }
    let b = Bounds::new(p, h)?;
    let scan = crate::vc::build(p, false);
    let timing = crate::emit::timing(p, h, with_source)?;
    let mut s = library();
    if with_source {
        super::origin::prelude(&mut s, true);
    }
    s.push_str("\n/- Clockwing instance follows. -/\n");
    s.push_str("set_option Elab.async false\n");
    for proof in [&scan, &timing] {
        s.push_str(
            proof
                .strip_prefix(IR)
                .ok_or("internal error assembling the IR proof")?,
        );
        s.push('\n');
    }
    let (period, phase, deadline, fresh, tail, jitter, work, clocked) = (
        p.period,
        h.phase,
        p.deadline,
        p.fresh,
        h.commit,
        h.jitter,
        analyze(p, h).cost,
        p.clock().is_some(),
    );
    let (first, finish, pair) = (b.begin, b.finish, b.paired);
    let (cut, head) = (b.cut, b.reachable_begin);
    writeln!(
        s,
        "
namespace Delivery
open ClockwingLower
set_option maxHeartbeats 32000000
set_option maxRecDepth 50000

def plan : Plan := ⟨{period},{phase},⟨{deadline},{fresh},{tail},{jitter},{work},{clocked}⟩,
  Instance.program,Instance.outputs,Instance.cellsDeclared⟩

theorem same_listing : plan.code = Scan.program ∧ plan.states = Scan.cellsDeclared ∧
    plan.outputs = Scan.outputs ∧ Instance.inputs = Scan.inputs := ⟨rfl,rfl,rfl,rfl⟩
theorem table : plan.table = Instance.objectWords.map (BitVec.ofNat 32) := by rfl
theorem verified : Logic.Verified plan := by
  constructor
  · constructor <;> decide
  · unfold Logic.Typed; decide
  · decide
  · exact Scan.correct

def published : List Nat := List.flatten ["
    )
    .unwrap();
    let mut chunks = bytes.chunks(48).peekable();
    while let Some(row) = chunks.next() {
        writeln!(
            s,
            "  {row:?}{}",
            if chunks.peek().is_some() { "," } else { "" }
        )
        .unwrap();
    }
    writeln!(
        s,
        "]
theorem exact_bytes : encode (lower plan) = published := by rfl
theorem parsed : Decode.read published = some (normalize (lower plan)) := by rfl

theorem counts : normal plan = {} ∧ first plan = {first} ∧ second plan = {} ∧
    Finish.resetBound plan = {} ∧ Finish.passBound plan = {} ∧
    Finish.staleBound plan = {} ∧ Finish.liveBound plan = {finish} := by decide
theorem paired : joint plan = {pair} := by decide
theorem limits : Transfer.caps plan = ⟨{first},{finish},{pair}⟩ := by
  simp only [Transfer.caps,counts.2.1,counts.2.2.2.2.2.2,paired]
  rfl

theorem artifact : Certified plan published {pair} := by
  rw [← paired]
  exact certify plan verified published exact_bytes parsed

theorem transfer : ∃ b, Decode.read published = some b ∧
    Transfer.Covers plan b ⟨{first},{finish},{pair}⟩ := by
  rw [← limits]
  exact Transfer.decoded_transfer plan verified.plan published parsed

theorem screen : Cut.Screen plan {cut} := by constructor <;> decide
theorem head : Cut.head plan {cut} = {head} := by decide
theorem reachable_limits : Transfer.validCaps plan {cut} = ⟨{head},{finish},{pair}⟩ := by
  simp only [Transfer.validCaps,head,counts.2.2.2.2.2.2,paired]
  rfl

theorem reachable : ∃ b, Decode.read published = some b ∧
    Transfer.CoversWhen (Logic.InRange plan) plan b ⟨{head},{finish},{pair}⟩ := by
  rw [← reachable_limits]
  exact Transfer.protected_transfer plan {cut} verified screen published parsed

theorem price : Transfer.Schedulable plan ⟨{head},{finish},{pair}⟩ :=
  Transfer.schedulable _ _ (by decide)

theorem service : Transfer.Runs plan published ⟨{head},{finish},{pair}⟩ :=
  Transfer.run_file _ verified _ _ parsed reachable (by decide)

#print axioms service
#print axioms same_listing
#print axioms table
#print axioms verified
#print axioms exact_bytes
#print axioms parsed
#print axioms counts
#print axioms paired
#print axioms limits
#print axioms artifact
#print axioms transfer
#print axioms screen
#print axioms head
#print axioms reachable_limits
#print axioms reachable
#print axioms price",
        b.normal, b.structural_finish, b.reset, b.commit, b.stale
    )
    .unwrap();
    if b.try_witness {
        writeln!(
            s,
            "
theorem maximum : Exact published {pair} := by
  rw [← paired]
  exact exact_maximum plan verified.plan published parsed (by decide)
#print axioms maximum"
        )
        .unwrap();
    }
    if b.try_witness && head + finish == pair {
        writeln!(
            s,
            "
theorem simultaneous : Transfer.Simultaneous published {head} {finish} := by
  apply Transfer.sharp_split plan {cut} {head} {finish} verified screen published parsed
  · rw [reachable_limits]
  · rw [reachable_limits]
  · exact maximum
#print axioms simultaneous

theorem saturated : Transfer.Saturates published {head} {finish} :=
  Transfer.full_cost _ _ _ _ parsed simultaneous
#print axioms saturated"
        )
        .unwrap();
    }
    s.push_str("end Delivery\n");
    Ok(s)
}

/// A quote covers the same directly emitted artifact, then checks the
/// supplied transfer counts and both budgets at all integer prices.
pub fn quoted(p: &Program, h: &Profile, offer: Offer) -> Check<String> {
    let q = offer.quote(p, h)?;
    let b = Bounds::new(p, h)?;
    let mut s = certificate(p, h, &crate::wasm(p, h)?)?;
    let (a, d, n) = (b.reachable_begin, b.finish, b.paired);
    let Offer {
        puts,
        gets,
        before,
        after,
    } = offer;
    let (front, back, pair, price) = (q.front, q.back, q.all, q.ceiling);
    writeln!(
        s,
        "
namespace Delivery
open ClockwingLower

theorem quote : Transfer.Quoted plan published ⟨{a},{d},{n}⟩
    ⟨{puts},{gets},{before},{after}⟩ {front} {back} {pair} {price} := by
  apply Transfer.quote_file _ _ _ _ _ _ _ _ service
  · unfold Transfer.Priceable
    decide
  · decide
  · decide

#print axioms quote
end Delivery"
    )
    .unwrap();
    Ok(s)
}
