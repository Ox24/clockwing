//! Static, independent periodic slots on a single non-preemptive lane.
use crate::{analyze, Check, Profile, Program};
use crate::{capacity, core::WORKSPACE, timing::analyze_count};
use std::fmt::Write;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Placement {
    pub phase: u32,
    pub ceiling: usize,
    pub phase_at_ceiling: u32,
}

// Each blocked peer supplies a lower bound on the next possible solution.
// Jump over their union, then re-evaluate all peers at the new point.
fn first(mut x: i64, hi: i64, length: i64, peers: &[(i64, i64, i64)]) -> Check<Option<u32>> {
    for _ in 0..100_000 {
        if x > hi {
            return Ok(None);
        }
        let mut skip = 0;
        for &(g, a, b) in peers {
            if b + length > g {
                return Ok(None);
            }
            let d = (x - a).rem_euclid(g);
            let hop = if d < b {
                b - d
            } else if d > g - length {
                g - d + b
            } else {
                0
            };
            skip = skip.max(hop);
        }
        if skip == 0 {
            return Ok(Some(x as u32));
        }
        x += skip;
    }
    Err("INCONCLUSIVE after 100000 placement steps".into())
}

/// Move only the first task. Hold all other phases and lengths fixed.
pub fn place(tasks: &[(Program, Profile)]) -> Check<Placement> {
    let ((p, h), rest) = tasks.split_first().ok_or("expected a task")?;
    p.require_periodic()?;
    if !rest.is_empty() {
        schedule(rest)?;
    }
    if h.memory < WORKSPACE as u32 {
        return Err("workspace exceeds memory budget".into());
    }
    let peers = rest
        .iter()
        .map(|(q, k)| {
            (
                gcd(p.period.into(), q.period.into()),
                k.phase.into(),
                analyze(q, k).response,
            )
        })
        .collect::<Vec<_>>();
    let bound = capacity(p, h);
    let search = |n: usize| -> Check<Option<u32>> {
        if n > bound {
            return Ok(None);
        }
        let r = analyze_count(p, h, n);
        let (lo, hi) = r
            .window
            .map_or((0, p.period as i64 - 1), |w| w.band(p.period, h.skew));
        first(lo, hi, r.response, &peers)
    };
    let (mut lo, mut hi) = (0, bound + 1);
    while hi - lo > 1 {
        let mid = (lo + hi) / 2;
        if search(mid)?.is_some() {
            lo = mid
        } else {
            hi = mid
        }
    }
    let phase = search(p.code.len())?.ok_or_else(|| {
        format!(
            "no phase for {} instructions · timing ceiling {lo}",
            p.code.len()
        )
    })?;
    Ok(Placement {
        phase,
        ceiling: lo,
        phase_at_ceiling: search(lo)?.ok_or("inconsistent capacity")?,
    })
}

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
        p.require_periodic()?;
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
