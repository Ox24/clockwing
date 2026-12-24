use crate::{analyze, Check, Profile, Program};
use std::fmt::Write;
mod blocks;

/// Close the abstract obligations over the numbers selected by this front end.
pub fn lean(p: &Program, h: &Profile) -> Check<String> {
    timing(p, h, false)
}

pub(crate) fn timing(p: &Program, h: &Profile, shared: bool) -> Check<String> {
    let report = analyze(p, h);
    report.require()?;
    let mut s = String::from(include_str!("../proofs/IR.lean"));
    if !shared {
        s.push_str(&include_str!("../proofs/Rules.lean").replacen("import Std", "", 1));
    }
    let listing = crate::vc::listing(p);
    let data = crate::words(p, h)?;
    let (t, d, f, n) = (p.period, p.deadline, p.fresh, p.code.len());
    let (j, k, b, z, c) = (h.jitter, h.step, h.fixed, h.commit, report.cost);
    let limit = crate::capacity(p, h);
    let wait = if p.release == crate::Release::Every {
        0
    } else {
        j
    };
    let mut reactions = String::new();
    for block in &p.blocks {
        if let (Some(budget), Some(latency)) = (block.within, block.latency(t, j)) {
            write!(
                reactions,
                " ∧ {} + ({b} + {k} * n + {z}) ≤ {budget}",
                latency.span
            )
            .unwrap();
        }
    }
    writeln!(
        s,
        "\nnamespace Instance\nopen Clockwing
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
{listing}
def objectWords : List Nat := {data:?}

theorem image_matches : objectWords = ClockwingIR.encode {t} {} {d} {f} {z} {j} {c} program := by decide
#print axioms image_matches

theorem deadline (xs : List Nat) (len : xs.length ≤ program.length)
    (prices : ∀ a ∈ xs, a ≤ {k}) :
    {j} + {b} + xs.sum + {z} ≤ {d} :=
  response xs {n} {k} {j} {b} {z} {d} (by rw [shape.2] at len; exact len) prices (by decide)

theorem workspace : {} ≤ ({} : Nat) := by decide
#print axioms deadline
#print axioms workspace",
        h.phase,
        crate::core::WORKSPACE,
        h.memory
    )
    .unwrap();
    if let Some(w) = report.window {
        let (lo, hi, x, r) = (w.lower, w.upper, h.phase, h.skew);
        writeln!(s, "def links : List Link := [").unwrap();
        for (i, l) in h.links.iter().enumerate() {
            writeln!(
                s,
                "  ⟨{}, {}, {}⟩{}",
                l.epoch,
                l.earliest,
                l.latest,
                if i + 1 == h.links.len() { "" } else { "," }
            )
            .unwrap();
        }
        let (best, m) = w.best(t);
        let last_read = h
            .links
            .iter()
            .map(|l| l.epoch + t as i64 + l.earliest - j as i64 - 1)
            .min()
            .unwrap();
        let last_age = h
            .links
            .iter()
            .map(|l| l.epoch + f as i64 - j as i64)
            .min()
            .unwrap();
        writeln!(
            s,
            "]
theorem band (x r : Int) (hr : 0 ≤ r) :
    (∀ l ∈ links, Observes l {t} {j} {c} {f} x r) ↔
      ({lo} : Int) + r ≤ x ∧ x + r ≤ ({hi} : Int) :=
  family links {t} {j} {c} {f} x r ({lo}) ({hi}) (by decide)
    (by decide) (by decide) hr (by unfold Extremes; decide)

theorem configured : (0 : Int) ≤ {x} ∧ ({x} : Int) < {t} ∧
    ∀ l ∈ links, Observes l {t} {j} {c} {f} {x} {r} :=
  ⟨by decide, by decide, (band {x} {r} (by decide)).mpr (by decide)⟩

theorem frontier (r : Int) (hr : 0 ≤ r) :
    (∃ x : Int, 0 ≤ x ∧ x < {t} ∧ ∀ l ∈ links, Observes l {t} {j} {c} {f} x r) ↔ r ≤ {m} := by
  have best : center ({lo}) ({hi}) {last} = {best} := by decide
  have edge : margin ({lo}) ({hi}) {best} = {m} := by decide
  have h := feasible ({lo}) ({hi}) {last} r (by decide)
  rw [best, edge] at h
  rw [← h]
  apply exists_congr
  intro x
  rw [band x r hr]
  omega

theorem ceiling (n : Int) (hn : 0 ≤ n) :
    (n ≤ 256{reactions} ∧ ∃ x : Int, 0 ≤ x ∧ x < {t} ∧
      (∀ l ∈ links, Observes l {t} {j} ({b} + {k} * n + {z}) {f} x {r}) ∧
      {j} + ({b} + {k} * n + {z}) ≤ {d}) ↔ n ≤ {limit} := by
  rw [budget links {t} {j} {f} ({lo}) ({last_read}) ({last_age}) {d} {r}
        ({b} + {k} * n + {z}) (by decide) (by decide) (by decide)
        (by omega) (by unfold Limits; decide)]
  omega

#print axioms configured
#print axioms frontier",
            last = t - 1
        )
        .unwrap();
    } else {
        writeln!(
            s,
            "theorem fresh : ({wait} + {c} : Nat) ≤ {f} := by decide
#print axioms fresh

theorem ceiling (n : Int) :
    (n ≤ 256{reactions} ∧ {j} + ({b} + {k} * n + {z}) ≤ {d} ∧ {wait} + {b} + {k} * n + {z} ≤ {f})
      ↔ n ≤ {limit} := by omega"
        )
        .unwrap();
    }
    s.push_str("#print axioms ceiling\nend Instance\n");
    blocks::append(&mut s, p, h, c, shared);
    Ok(s)
}

/// Produce one standalone Rust crate. No user text is emitted as executable code.
pub fn rust(p: &Program, h: &Profile) -> Check<String> {
    let data = crate::words(p, h)?;
    let kernel = include_str!("../kernel/src/lib.rs")
        .replace("#![no_std]", "")
        .replace(
            "pub mod domain;",
            &format!(
                "pub mod domain {{\n{}\n}}",
                include_str!("../kernel/src/domain.rs")
            ),
        )
        .replace(
            "pub mod process;",
            &format!(
                "pub mod process {{\n{}\n}}",
                include_str!("../kernel/src/process.rs")
            ),
        )
        .replace(
            "pub mod image;",
            &format!(
                "pub mod image {{\n{}\n}}",
                include_str!("../kernel/src/image.rs")
            ),
        )
        .replace(
            "pub mod io;",
            &format!("pub mod io {{\n{}\n}}", include_str!("../kernel/src/io.rs")),
        );
    let mut s=format!("// Generated by Clockwing {}. Compile with Rust 2021.\n#![no_std]\npub mod kernel {{\n{kernel}\n}}\nuse kernel::*;\n",env!("CARGO_PKG_VERSION"));
    writeln!(
        s,
        "pub const WORDS: &[u32] = &{data:?};
const OBJECT: image::Object<{}> = image::Object::expand(WORDS);
pub const PERIOD: u32 = OBJECT.period;
pub const PHASE: u32 = OBJECT.phase;
pub static TASK: Task<'static> = OBJECT.task();",
        p.code.len()
    )
    .unwrap();
    s.push_str(include_str!("target_wasm.inc"));
    Ok(s)
}
