//! clockwing route networks/cooling.route
mod certificate;
mod history;
mod lineage;
mod model;
mod replay;
#[cfg(test)]
mod tests;

use crate::{Check, Profile, Program};
pub use model::Route;
use model::{analyze_line, calendar, Failure, Stage};
use std::fmt::Write;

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

/// Only an admitted route can be replayed or used to generate a proof.
/// Both front ends share these checks and the same job simulator.
pub struct Analysis<'a> {
    route: &'a Route,
    stages: Vec<Stage>,
}

impl Route {
    pub fn sweep(&self) -> Check<String> {
        sweep(self, &calendar(&self.clocks())?)
    }

    pub fn analyze(&self) -> Check<Analysis<'_>> {
        let clocks = self.clocks();
        let jobs = calendar(&clocks)?;
        let stages = analyze_line(&clocks, &self.wires, &jobs).map_err(Failure::message)?;
        Ok(Analysis {
            route: self,
            stages,
        })
    }
}

impl Analysis<'_> {
    pub fn report(&self) -> String {
        report(self.route, &self.stages)
    }

    pub fn certificate(&self) -> Check<String> {
        certificate::lean(self.route, &self.stages)
    }

    pub fn replay(&self, input: &str) -> Check<String> {
        replay::replay(self.route, input)
    }

    pub fn lineage(&self, input: &str) -> Check<String> {
        replay::trace(self.route, input, true)
    }

    pub fn entries(&self) -> impl Iterator<Item = (&Program, &Profile)> {
        self.route.nodes.iter().map(|n| (&n.program, &n.host))
    }

    /// Check the exact names reported by the trusted Lean process.
    pub fn claims(&self) -> Vec<String> {
        let mut claims = vec![];
        for (i, node) in self.route.nodes.iter().enumerate() {
            if node.clock.depth.is_some() {
                claims.push(format!("RouteCertificate.lookback{i}"));
            }
            if i == 0 {
                continue;
            }
            if self.stages[i - 1].history.is_some() {
                claims.push(format!("RouteCertificate.history{i}"));
                claims.push(format!("RouteCertificate.oldestAt{i}"));
            }
            for claim in ["stable", "attained", "handoff"] {
                claims.push(format!("RouteCertificate.{claim}{i}"));
            }
        }
        claims
    }
}
