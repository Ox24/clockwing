//! Multi-rate timing analysis for a line of independent controllers.
use crate::{analyze, compile, Check, Profile, Program};
#[cfg(not(target_arch = "wasm32"))]
use std::path::Path;

pub const MAX_VISITS: i64 = 1_000_000;

#[derive(Clone, Copy, Debug)]
pub struct Clock {
    pub period: i64,
    pub phase: i64,
    pub error: i64,
    pub jitter: i64,
    pub response: i64,
    pub fresh: i64,
    pub depth: Option<i64>,
    pub history: Option<i64>,
}

impl Clock {
    pub fn release(self, k: i64) -> i64 {
        k * self.period + self.phase
    }
}

pub struct Node {
    pub program: Program,
    pub host: Profile,
    pub clock: Clock,
}

#[derive(Clone, Copy, Debug)]
pub struct Wire {
    pub min: i64,
    pub max: i64,
}

pub struct Route {
    pub(super) nodes: Vec<Node>,
    pub(super) wires: Vec<Wire>,
}

#[cfg(not(target_arch = "wasm32"))]
fn read(path: &Path) -> Check<String> {
    std::fs::read_to_string(path).map_err(|e| format!("{} — {e}", path.display()))
}

impl Route {
    #[cfg(not(target_arch = "wasm32"))]
    pub fn parse(path: &Path) -> Check<Self> {
        let root = path.parent().ok_or("missing route directory")?;
        Self::from_source(root, &read(path)?)
    }

    #[cfg(not(target_arch = "wasm32"))]
    pub(super) fn from_source(root: &Path, source: &str) -> Check<Self> {
        Self::load(source, |name| read(&root.join(name)))
    }

    /// The caller supplies file contents. A browser passes a closed project
    /// and never resolves a missing entry against a URL or the filesystem.
    pub fn load(source: &str, mut load: impl FnMut(&str) -> Check<String>) -> Check<Self> {
        if source.len() > 16384 {
            return Err("route exceeds 16 KiB".into());
        }
        let mut nodes: Vec<Node> = vec![];
        let mut wires = vec![];
        for (i, line) in source.lines().enumerate() {
            let tokens: Vec<_> = line.split('#').next().unwrap().split_whitespace().collect();
            let bad = || format!("route line {} — expected alternating node and wire", i + 1);
            let number = |x: &str| x.parse::<u32>().map(i64::from).map_err(|_| bad());
            match &tokens[..] {
                [] => (),
                ["node", cw, host, error, rest @ ..]
                    if nodes.len() == wires.len() && nodes.len() < 32 =>
                {
                    let history = match rest {
                        [] => None,
                        ["history", limit] if !nodes.is_empty() && number(limit)? > 0 => {
                            Some(number(limit)?)
                        }
                        _ => {
                            return Err(format!(
                                "line {} — expected a positive history budget on a receiving node",
                                i + 1
                            ))
                        }
                    };
                    let p = compile(&load(cw)?)?;
                    p.require_periodic()?;
                    let h = Profile::parse(&load(host)?)?;
                    let r = analyze(&p, &h);
                    r.require().map_err(|e| format!("{} — {e}", p.name))?;
                    if !h.links.is_empty() || p.inputs.len() != 1 || p.outputs.len() != 1 {
                        return Err(format!(
                            "{} needs one input, one output and a local profile",
                            p.name
                        ));
                    }
                    if nodes.iter().any(|n| n.program.name == p.name) {
                        return Err(format!("duplicate task {}", p.name));
                    }
                    if let Some(sender) = nodes.last() {
                        let a = sender.program.outputs[0].1;
                        let b = p.inputs[0].1;
                        if a.bit != b.bit || a.low < b.low || a.high > b.high {
                            return Err(format!(
                                "incompatible wire {} to {}",
                                sender.program.name, p.name
                            ));
                        }
                    }
                    let clock = Clock {
                        period: p.period.into(),
                        phase: h.phase.into(),
                        error: number(error)?,
                        jitter: h.jitter.into(),
                        response: r.response,
                        fresh: p.fresh.into(),
                        depth: super::history::depth(&p),
                        history,
                    };
                    if history.is_some()
                        && (clock.depth.is_none() || nodes.iter().any(|n| n.clock.depth.is_none()))
                    {
                        return Err(format!(
                            "INCONCLUSIVE — feedback prevents a finite history certificate for {}",
                            p.name
                        ));
                    }
                    if clock.response + 2 * clock.error > clock.period {
                        return Err(format!("{} releases can overlap after clock error", p.name));
                    }
                    nodes.push(Node {
                        program: p,
                        host: h,
                        clock,
                    });
                }
                ["wire", min, max] if nodes.len() == wires.len() + 1 => {
                    let w = Wire {
                        min: number(min)?,
                        max: number(max)?,
                    };
                    if w.min > w.max {
                        return Err(format!("route line {} — reversed wire interval", i + 1));
                    }
                    wires.push(w);
                }
                _ => return Err(bad()),
            }
        }
        if nodes.len() < 2 || wires.len() + 1 != nodes.len() {
            return Err("expected 2 to 32 nodes with a wire between each pair".into());
        }
        Ok(Self { nodes, wires })
    }

    pub(super) fn clocks(&self) -> Vec<Clock> {
        self.nodes.iter().map(|n| n.clock).collect()
    }
}

/// Choose the newest sender release certain to have arrived before even
/// the earliest read. A later one must be absent at even the latest read.
#[derive(Clone, Copy, Debug)]
pub struct Selection {
    pub index: i64,
    pub arrival_slack: i64,
    pub overwrite_slack: i64,
}

pub fn select(a: Clock, b: Clock, w: Wire, read: i64) -> Selection {
    let earliest = read - b.error;
    let latest = read + b.error + b.jitter;
    let index = (earliest - a.phase - a.error - a.response - w.max).div_euclid(a.period);
    let arrive = a.release(index) + a.error + a.response + w.max;
    let next = a.release(index + 1) - a.error + w.min;
    Selection {
        index,
        arrival_slack: earliest - arrive,
        overwrite_slack: next - latest - 1,
    }
}

#[derive(Debug)]
pub struct Stage {
    pub repeat: i64,
    pub jobs: i64,
    pub arrival_slack: i64,
    pub overwrite_slack: i64,
    pub worst_age: i64,
    pub history: Option<(i64, i64)>,
    pub separate_age: i64,
    pub witness: Vec<i64>,
}

fn gcd(mut a: i64, mut b: i64) -> i64 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

#[derive(Debug)]
pub enum Failure {
    Ambiguous(usize, String),
    Stale(usize, String),
    History(usize, String),
}

impl Failure {
    pub fn message(self) -> String {
        match self {
            Self::Ambiguous(_, s) | Self::Stale(_, s) | Self::History(_, s) => s,
        }
    }
}

/// A full set of residues for every prefix. Limit work before multiplying
/// by a large period. Given the u32 inputs, all accepted times fit i64.
pub fn calendar(clocks: &[Clock]) -> Check<Vec<(i64, i64)>> {
    let mut repeat = clocks[0].period;
    let mut visits = 0;
    let mut result = vec![];
    for (end, target) in clocks.iter().enumerate().skip(1) {
        let jobs = repeat / gcd(repeat, target.period);
        if jobs > (MAX_VISITS - visits) / end as i64 {
            return Err(format!(
                "INCONCLUSIVE — more than {MAX_VISITS} link visits at node {end}"
            ));
        }
        visits += jobs * end as i64;
        repeat = jobs * target.period;
        result.push((repeat, jobs));
    }
    Ok(result)
}

pub fn analyze_line(
    clocks: &[Clock],
    wires: &[Wire],
    calendar: &[(i64, i64)],
) -> Result<Vec<Stage>, Failure> {
    let mut sum_deltas = 0;
    let mut reports = vec![];
    for (i, &(repeat, jobs)) in calendar.iter().enumerate() {
        let end = i + 1;
        let target = clocks[end];
        let mut out = Stage {
            repeat,
            jobs,
            arrival_slack: i64::MAX,
            overwrite_slack: i64::MAX,
            worst_age: -1,
            history: None,
            separate_age: 0,
            witness: vec![],
        };
        let mut max_delta = 0;
        let mut path = vec![0; end + 1];
        for job in 0..jobs {
            path[end] = job;
            for k in (1..=end).rev() {
                let read = clocks[k].release(path[k]);
                let sender = clocks[k - 1];
                let s = select(sender, clocks[k], wires[k - 1], read);
                if s.overwrite_slack < 0 {
                    return Err(Failure::Ambiguous(k,format!(
                        "AMBIGUOUS — node {k} job {} at nominal {read} us can read sender job {} or a newer one. Next earliest arrival {} us, latest read {} us",
                        path[k], s.index, sender.release(s.index+1)-sender.error+wires[k-1].min,
                        read+clocks[k].error+clocks[k].jitter
                    )));
                }
                path[k - 1] = s.index;
                if k == end {
                    out.arrival_slack = out.arrival_slack.min(s.arrival_slack);
                    out.overwrite_slack = out.overwrite_slack.min(s.overwrite_slack);
                    max_delta = max_delta.max(read - sender.release(s.index));
                }
            }
            let latest_finish = target.release(job) + target.error + target.response;
            let earliest_origin = clocks[0].release(path[0]) - clocks[0].error;
            if let Some(first) = super::history::oldest(clocks, wires, end, job) {
                let bound = latest_finish - first;
                if out.history.is_none_or(|(prior, _)| bound > prior) {
                    out.history = Some((bound, job));
                }
            }
            let age = latest_finish - earliest_origin;
            if age > out.worst_age {
                out.worst_age = age;
                out.witness.clone_from(&path);
            }
        }
        sum_deltas += max_delta;
        out.separate_age = sum_deltas + clocks[0].error + target.error + target.response;
        if out.worst_age > target.fresh {
            return Err(Failure::Stale(
                end,
                format!(
                    "STALE — node {end}, sender-to-sink jobs {:?}, age {} us exceeds {} us",
                    out.witness, out.worst_age, target.fresh
                ),
            ));
        }
        if let Some(limit) = target.history {
            match out.history {
                Some((bound,_)) if bound<=limit => (),
                Some((bound,k)) => return Err(Failure::History(end,format!(
                    "HISTORY — node {end} job {k}, potential input age {bound} us exceeds {limit} us"))),
                None => return Err(Failure::History(end,"INCONCLUSIVE — no finite history bound".into())),
            }
        }
        reports.push(out);
    }
    Ok(reports)
}
