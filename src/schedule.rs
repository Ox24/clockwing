//! Static, independent periodic slots on a single non-preemptive lane.
use crate::{analyze, Check, Profile, Program};
use std::fmt::Write;

fn gcd(mut a: i64, mut b: i64) -> i64 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

/// A and B have half-open reserved slots of lengths ra and rb.
/// Start differences are a residue class modulo the periods' gcd.
pub fn separation(a: (u32, u32, u32), b: (u32, u32, u32)) -> Option<i64> {
    let ((ta, pa, ra), (tb, pb, rb)) = (a, b);
    if ta == 0 || tb == 0 || ra == 0 || rb == 0 || ra > ta || rb > tb {
        return None;
    }
    let g = gcd(ta.into(), tb.into());
    let d = (pb as i64 - pa as i64).rem_euclid(g);
    Some((d - ra as i64).min(g - d - rb as i64))
}

pub fn schedule(tasks: &[(Program, Profile)]) -> Check<String> {
    if tasks.is_empty() || tasks.len() > 128 {
        return Err("schedule expects 1 to 128 tasks".into());
    }
    let mut placed = Vec::new();
    let mut s = String::new();
    for (p, h) in tasks {
        let r = analyze(p, h);
        r.require().map_err(|e| format!("{} — {e}", p.name))?;
        let slot = (p.period, h.phase, r.response as u32);
        for &(name, other) in &placed {
            let gap = separation(other, slot).ok_or("invalid slot")?;
            if gap < 0 {
                return Err(format!(
                    "slot collision between {name} and {} (signed gap {gap} us)",
                    p.name
                ));
            }
        }
        placed.push((&p.name, slot));
        writeln!(
            s,
            "{} · period {} us · reserved [{}, {}) us",
            p.name,
            p.period,
            h.phase,
            h.phase as i64 + r.response
        )
        .unwrap();
    }
    writeln!(
        s,
        "{} independent tasks · no overlapping reservations",
        tasks.len()
    )
    .unwrap();
    Ok(s)
}
