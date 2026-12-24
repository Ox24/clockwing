//! clockwing route networks/cooling.route
mod certificate;
mod history;
mod model;
mod replay;
#[cfg(test)]
mod tests;

use clockwing_lang::Check;
use model::{analyze_line, calendar, Failure, Route, Stage};
use std::fmt::Write;
use std::path::Path;

fn report(r: &Route, reports: &[Stage]) -> String {
    let mut text = format!(
        "{} · independent nodes, latest generation, steady state\n",
        r.nodes[0].program.name
    );
    for (stage, n) in reports.iter().zip(&r.nodes[1..]) {
        writeln!(
            text,
            "→ {} · {} jobs every {} us",
            n.program.name, stage.jobs, stage.repeat
        )
        .unwrap();
        writeln!(
            text,
            "  Minimum arrival slack {} us · overwrite slack {} us",
            stage.arrival_slack, stage.overwrite_slack
        )
        .unwrap();
        writeln!(
            text,
            "  Oldest new sample {} / {} us · jobs {:?} · separate maxima {} us",
            stage.worst_age, n.clock.fresh, stage.witness, stage.separate_age
        )
        .unwrap();
    }
    for (stage, node) in reports.iter().zip(&r.nodes[1..]) {
        match stage.history {
            Some((bound, job)) => {
                let limit = node
                    .clock
                    .history
                    .map_or_else(|| "no limit requested".into(), |n| format!("limit {n} us"));
                writeln!(
                    text,
                    "{} · input history ≤ {bound} us at job {job} · {limit}",
                    node.program.name
                )
                .unwrap();
            }
            None => writeln!(
                text,
                "{} · feedback, no finite input history certificate",
                node.program.name
            )
            .unwrap(),
        }
    }
    text.push_str("ADMITTED under the route assumptions\n");
    text
}

/// Exhaust all integer phase pairs for a three-node route. Emit runs with
/// inclusive starts and exclusive ends to keep the result small.
fn sweep(r: &Route, calendar: &[(i64, i64)]) -> Check<String> {
    if r.nodes.len() != 3 {
        return Err("a phase sweep requires exactly three nodes".into());
    }
    let mut clocks = r.clocks();
    let pairs = clocks[1].period as i128 * clocks[2].period as i128;
    let per_pair = calendar[0].1 + 2 * calendar[1].1;
    if pairs > 1_000_000 || 2 * pairs * per_pair as i128 > 20_000_000 {
        return Err(
            "INCONCLUSIVE — sweep exceeds one million pairs or 20 million link visits".into(),
        );
    }
    let mut csv = String::from("middle_us,last_start_us,last_end_exclusive_us,outcome\n");
    for a in 0..clocks[1].period {
        clocks[1].phase = a;
        let mut start = 0;
        let mut prior = "";
        for b in 0..clocks[2].period {
            clocks[2].phase = b;
            let result = match analyze_line(&clocks, &r.wires, calendar) {
                Ok(_) => "admitted",
                Err(Failure::Ambiguous(1, _)) => "middle_ambiguous",
                Err(Failure::Stale(1, _)) => "middle_stale",
                Err(Failure::Ambiguous(2, _)) => "last_ambiguous",
                Err(Failure::Stale(2, _)) => "last_stale",
                Err(Failure::History(1, _)) => "middle_history",
                Err(Failure::History(2, _)) => "last_history",
                Err(e) => return Err(e.message()),
            };
            if result != prior {
                if b > 0 {
                    writeln!(csv, "{a},{start},{b},{prior}").unwrap();
                }
                start = b;
                prior = result;
            }
        }
        writeln!(csv, "{a},{start},{},{prior}", clocks[2].period).unwrap();
    }
    Ok(csv)
}

pub fn run(args: &[String]) -> Check<String> {
    let usage = "expected ROUTE [--verify | --lean | --sweep | --replay TRACE]";
    let path = args.first().ok_or(usage)?;
    let r = Route::parse(Path::new(path))?;
    let clocks = r.clocks();
    let calendar = calendar(&clocks)?;
    if args[1..] == ["--sweep"] {
        return sweep(&r, &calendar);
    }
    let summaries = analyze_line(&clocks, &r.wires, &calendar).map_err(Failure::message)?;
    match &args[1..] {
        [] => Ok(report(&r, &summaries)),
        [flag] if flag == "--lean" => certificate::lean(&r, &summaries),
        [flag] if flag == "--verify" => {
            let proof = certificate::lean(&r, &summaries)?;
            let mut text = report(&r, &summaries);
            for n in &r.nodes {
                super::verify(&n.program, &n.host)
                    .map_err(|e| format!("{} — {e}", n.program.name))?;
                writeln!(
                    text,
                    "{} · local Lean and Z3 obligations checked",
                    n.program.name
                )
                .unwrap();
            }
            let checked = super::checker("lean", &["--stdin"], proof)?;
            for (i, node) in r.nodes.iter().enumerate() {
                if node.clock.depth.is_some()
                    && !checked.contains(&format!("'RouteCertificate.lookback{i}'"))
                {
                    return Err("missing Lean lookback bound".into());
                }
            }
            for i in 1..r.nodes.len() {
                if summaries[i - 1].history.is_some()
                    && (!checked.contains(&format!("'RouteCertificate.history{i}'"))
                        || !checked.contains(&format!("'RouteCertificate.oldestAt{i}'")))
                {
                    return Err("missing Lean history bounds".into());
                }
                for claim in ["stable", "attained", "handoff"] {
                    if !checked.contains(&format!("'RouteCertificate.{claim}{i}'")) {
                        return Err("missing Lean route declarations".into());
                    }
                }
            }
            text.push_str(
                "Lean · generation selection and age bounds for all integer releases checked\n",
            );
            text.push_str(&checked);
            Ok(text)
        }
        [flag, trace] if flag == "--replay" => replay::replay(&r, &super::read(trace)?),
        _ => Err(usage.into()),
    }
}
