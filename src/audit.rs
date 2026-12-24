use crate::{analyze, Check, Profile, Program};
use std::fmt::Write;

/// Observations can disprove a bound. Absence of a counterexample proves none.
pub fn audit(p: &Program, h: &Profile, csv: &str) -> Check<String> {
    let budget = analyze(p, h);
    budget.require()?;
    let mut lines = csv.lines();
    if lines.next() != Some("cycle,wake_ns,prepare_ns,finish_ns,status") {
        return Err("expected cycle,wake_ns,prepare_ns,finish_ns,status".into());
    }
    let names = ["snapshot jitter", "preparation", "handoff", "response"];
    let limits = [
        h.jitter as u64,
        (budget.cost - h.commit as i64) as u64,
        h.commit as u64,
        p.deadline as u64,
    ];
    let mut misses = [0; 4];
    let mut maximum = [0; 4];
    let mut first = [0; 4];
    let mut count = 0;
    for (i, s) in lines.enumerate() {
        let err = || format!("invalid observation at line {}", i + 2);
        let mut fields = s.split(',');
        let mut num = || {
            fields
                .next()
                .ok_or_else(err)?
                .parse::<u64>()
                .map_err(|_| err())
        };
        let cycle = num()?;
        let (wake, prep, tail) = (num()?, num()?, num()?);
        if !matches!(fields.next(), Some("Ok" | "Late")) || fields.next().is_some() {
            return Err(err());
        }
        let elapsed = wake
            .checked_add(prep)
            .and_then(|x| x.checked_add(tail))
            .ok_or_else(err)?;
        for (k, v) in [wake, prep, tail, elapsed].into_iter().enumerate() {
            maximum[k] = maximum[k].max(v);
            if v > limits[k] * 1000 {
                if misses[k] == 0 {
                    first[k] = cycle;
                }
                misses[k] += 1;
            }
        }
        count += 1;
    }
    if count == 0 {
        return Err("no observations".into());
    }
    let mut s = format!("{count} observations · timing only\n");
    for k in 0..4 {
        write!(
            s,
            "{} · maximum {} ns · limit {} ns · {} violations",
            names[k],
            maximum[k],
            limits[k] * 1000,
            misses[k]
        )
        .unwrap();
        if misses[k] > 0 {
            write!(s, " · first cycle {}", first[k]).unwrap();
        }
        s.push('\n');
    }
    if misses.iter().any(|&m| m != 0) {
        Err(format!("PROFILE CONTRADICTED\n{s}"))
    } else {
        Ok(format!(
            "No counterexample observed. Bounds still require justification.\n{s}"
        ))
    }
}
