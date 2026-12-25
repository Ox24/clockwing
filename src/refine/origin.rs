//! Check literal source and host bytes with a separate grammar and expander.
//! Identifiers and remarks enter certificates as decimal bytes only.
use crate::{compiler::Kind, refine::Bounds, Check, Instance, Profile, Program};
use std::fmt::Write;

pub(crate) fn library(s: &mut String, text: &str) {
    s.push_str("\nsection\n");
    for line in text.lines() {
        if !line.starts_with("import ") && !line.starts_with("#print axioms ") {
            s.push_str(line);
            s.push('\n');
        }
    }
    s.push_str("end\n");
}

pub(crate) fn bytes(s: &mut String, name: &str, data: &[u8]) {
    writeln!(s, "def {name} : List Nat := List.flatten [").unwrap();
    let mut parts = data.chunks(48).peekable();
    while let Some(row) = parts.next() {
        writeln!(
            s,
            "  {row:?}{}",
            if parts.peek().is_some() { "," } else { "" }
        )
        .unwrap();
    }
    s.push_str("]\n");
}

fn key(name: &str) -> String {
    format!("packWord {:?}", name.as_bytes())
}

fn path(name: &str) -> String {
    if name.is_empty() {
        return "[]".into();
    }
    format!(
        "[{}]",
        name.split('.').map(key).collect::<Vec<_>>().join(", ")
    )
}

fn pins(fields: &[(String, u8)]) -> String {
    let v = fields
        .iter()
        .map(|(name, slot)| format!("({}, {slot})", key(name)))
        .collect::<Vec<_>>();
    format!("[{}]", v.join(", "))
}

fn optional(v: Option<u32>) -> String {
    v.map_or_else(|| "none".into(), |x| format!("some {x}"))
}

fn scope(name: &str) -> (&str, &str) {
    name.rsplit_once('.').unwrap_or(("", name))
}

/// Completion order is unambiguous even when a block aliases a single
/// register and all sibling ranges have zero width at the same boundary.
fn postorder(p: &Program) -> Vec<&Instance> {
    let mut stack: Vec<&Instance> = Vec::new();
    let mut calls = Vec::new();
    for call in &p.instances {
        let depth = call.path.matches('.').count();
        while stack.len() > depth {
            calls.push(stack.pop().unwrap());
        }
        stack.push(call);
    }
    calls.extend(stack.into_iter().rev());
    calls
}

pub(crate) fn image(s: &mut String, p: &Program) {
    writeln!(
        s,
        "def taskHeader : Header := ⟨{},{},{},{},{},.{}⟩",
        key(&p.name),
        p.period,
        p.deadline,
        p.fresh,
        optional(p.clock()),
        match p.release {
            crate::Release::Every => "periodic",
            crate::Release::Call => "call",
            crate::Release::Sporadic => "sporadic",
        }
    )
    .unwrap();
    let mut owners: Vec<_> = p.states.iter().map(|name| (name.as_str(), 0)).collect();
    let mut delays = Vec::new();
    for b in &p.blocks {
        match b.kind {
            Kind::Rise | Kind::Fall => owners[b.cell] = (&b.name, 1),
            Kind::Delay { duration, cap } => {
                owners[b.cell] = (&b.name, 2);
                owners[b.cell + 1] = (&b.name, 3);
                delays.push(format!(
                    "⟨{},{},{},{duration},{cap},{}⟩",
                    b.first_slot,
                    b.source,
                    b.cell,
                    optional(b.within)
                ));
            }
        }
    }
    let owners = owners
        .iter()
        .enumerate()
        .map(|(i, (name, role))| {
            if !p.functions.is_empty() {
                let scope = p
                    .instances
                    .iter()
                    .rfind(|call| call.cells.contains(&i))
                    .map_or("", |call| call.path.as_str());
                return format!("⟨{},{i},0⟩", path(scope));
            }
            let (prefix, n) = scope(name);
            format!("⟨{},{},{role}⟩", path(prefix), key(n))
        })
        .collect::<Vec<_>>();
    let calls = postorder(p)
        .iter()
        .map(|x| {
            format!(
                "⟨{},{},{},{},{},{},{},{}⟩",
                path(&x.path),
                key(&x.block),
                x.slots.start,
                x.slots.end,
                x.cells.start,
                x.cells.end,
                pins(&x.inputs),
                pins(&x.outputs)
            )
        })
        .collect::<Vec<_>>();
    let fields = p
        .payloads
        .iter()
        .map(|(slot, tags)| format!("({slot}, {tags:?})"))
        .collect::<Vec<_>>()
        .join(", ");
    writeln!(s, "def payloads : Payloads := [{fields}]").unwrap();
    writeln!(s,"def expected : Image := ⟨taskHeader, Scan.program, Scan.inputs, Scan.outputs, Scan.cellsDeclared,
  [{}],
  [{}],
  [{}], payloads, {:?}⟩",owners.join(",\n   "),calls.join(",\n   "),delays.join(",\n   "),p.invariants).unwrap();
}

fn declarations(s: &mut String, p: &Program, h: &Profile) {
    image(s, p);
    let links = h
        .links
        .iter()
        .map(|l| {
            format!(
                "⟨{:?},({}),{},{}⟩",
                l.name.as_bytes(),
                l.epoch,
                l.earliest,
                l.latest
            )
        })
        .collect::<Vec<_>>();
    writeln!(
        s,
        "def host : Host := ⟨{},{},{},{},{},{},{},[{}]⟩",
        h.jitter,
        h.fixed,
        h.step,
        h.commit,
        h.memory,
        h.phase,
        h.skew,
        links.join(",\n  ")
    )
    .unwrap();
}

pub(crate) fn prelude(s: &mut String, full: bool) {
    // A byte-identical prelude lets a single Lean process validate all
    // generated proofs without trusting a cache of compiled definitions.
    for module in [
        include_str!("../../proofs/Rules.lean"),
        include_str!("../../proofs/Timer.lean"),
        include_str!("../../proofs/Templates.lean"),
        include_str!("../../proofs/Blocks.inc"),
        include_str!("../../proofs/Lexer.lean"),
        include_str!("../../proofs/Syntax.lean"),
        include_str!("../../proofs/Expansion.lean"),
        include_str!("../../proofs/FunctionTree.lean"),
        include_str!("../../proofs/FunctionData.lean"),
        include_str!("../../proofs/FunctionExpr.lean"),
        include_str!("../../proofs/FunctionSyntax.lean"),
        include_str!("../../proofs/FunctionFlow.lean"),
        include_str!("../../proofs/FunctionValues.lean"),
        include_str!("../../proofs/FunctionRanges.lean"),
        include_str!("../../proofs/FunctionCode.lean"),
        include_str!("../../proofs/Horizon.lean"),
        include_str!("../../proofs/Functions.lean"),
        include_str!("../../proofs/Isolation.lean"),
        include_str!("../../proofs/HostProfile.lean"),
    ] {
        library(s, module);
    }
    if full {
        for proof in [
            include_str!("../../proofs/Clockwing/Origin.lean"),
            include_str!("../../proofs/Contract.lean"),
            include_str!("../../proofs/Library.lean"),
            include_str!("../../proofs/Invariants.lean"),
            include_str!("../../proofs/Clockwing/GuestState.lean"),
            include_str!("../../proofs/Failures.lean"),
            include_str!("../../proofs/Sharing.lean"),
            include_str!("../../proofs/Clockwing/GuestSharing.lean"),
        ] {
            library(s, proof);
        }
    }
}

fn append(s: &mut String, p: &Program, h: &Profile, source: &str, profile: &str) {
    s.push_str("\nnamespace Origin\nopen ClockwingFront\nset_option maxHeartbeats 32000000\nset_option maxRecDepth 50000\n");
    bytes(s, "source", source.as_bytes());
    bytes(s, "profile", profile.as_bytes());
    declarations(s, p, h);
    s.push_str(
        "
theorem expansion : ClockwingFront.read source = some expected := by decide +kernel
theorem configuration : Host.read profile = some host := by decide +kernel
theorem cells : owned expected = true := by decide +kernel
theorem budgets : Host.passes host expected = true := by decide +kernel
theorem separate : Separate expected := isolation expected cells
theorem schedule : Host.Admitted host expected := Host.admission host expected budgets

#print axioms expansion
#print axioms configuration
#print axioms cells
#print axioms budgets
#print axioms separate
#print axioms schedule
",
    );
}

/// A smaller check for the front end and the configured scheduling model.
/// The full file theorem additionally needs the functional obligations.
pub fn expansion(p: &Program, h: &Profile, source: &str, profile: &str) -> Check<String> {
    crate::analyze(p, h).require()?;
    let mut s = String::from(include_str!("../../proofs/IR.lean"));
    prelude(&mut s, false);
    s.push_str("\n/- Clockwing expansion follows. -/\nnamespace Scan\nopen ClockwingIR\nset_option maxHeartbeats 4000000\nset_option maxRecDepth 8192\n");
    s.push_str(&crate::vc::listing(p));
    s.push_str("end Scan\n");
    append(&mut s, p, h, source, profile);
    s.push_str("end Origin\n");
    Ok(s)
}

/// Source and host are independent byte claims. A mismatch in expansion,
/// layout, configuration, semantics or serialization prevents acceptance.
pub fn attest(p: &Program, h: &Profile, source: &str, profile: &str, file: &[u8]) -> Check<String> {
    let b = Bounds::new(p, h)?;
    let mut s = super::proof::script(p, h, file, true)?;
    append(&mut s, p, h, source, profile);
    writeln!(
        s,
        "
theorem from_source : Delivered source profile Delivery.published ⟨{},{},{}⟩ :=
  delivered _ _ _ _ expected host Delivery.plan expansion configuration cells budgets
    Scan.layout rfl Delivery.verified Delivery.artifact Delivery.service
theorem invariants : ClockwingState.Guest.Protected source profile Delivery.published :=
  ClockwingState.Guest.protected_file expansion configuration rfl Delivery.verified
    Delivery.artifact (by decide +kernel)
theorem sharing : ClockwingSharing.Guest.Preserved source profile Delivery.published ⟨{},{},{}⟩ :=
  ClockwingSharing.Guest.preserved expansion (by decide +kernel) from_source
theorem slots : (ClockwingSharing.entry source).map Functions.Expansion.numbers =
    some {:?} := by decide +kernel
#print axioms slots
#print axioms sharing
#print axioms from_source
#print axioms invariants
end Origin",
        b.reachable_begin,
        b.finish,
        b.paired,
        b.reachable_begin,
        b.finish,
        b.paired,
        p.slot_map()
    )
    .unwrap();
    Ok(s)
}
