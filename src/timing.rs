use crate::{core::WORKSPACE, Check, Program};
use std::collections::BTreeMap;

#[derive(Debug, Clone)]
pub struct Link {
    pub name: String,
    pub epoch: i64,
    pub earliest: i64,
    pub latest: i64,
}

#[derive(Debug, Clone)]
pub struct Profile {
    pub jitter: u32,
    pub fixed: u32,
    pub step: u32,
    pub commit: u32,
    pub memory: u32,
    pub phase: u32,
    pub skew: u32,
    pub links: Vec<Link>,
}
impl Profile {
    pub fn parse(src: &str) -> Check<Self> {
        if src.len() > 16384 {
            return Err("profile exceeds 16 KiB".into());
        }
        let mut map = BTreeMap::new();
        let mut links: Vec<Link> = vec![];
        for (i, s) in src.lines().enumerate() {
            let v: Vec<_> = s.split('#').next().unwrap().split_whitespace().collect();
            let err = || format!("profile line {} — malformed or duplicate field", i + 1);
            let parse = |w: &str| w.parse::<u32>().map_err(|_| err());
            match &v[..] {
                [] => (),
                ["link", name, epoch, lo, hi] => {
                    if name.is_empty()
                        || !name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
                        || links.len() >= 32
                        || links.iter().any(|l| l.name == *name)
                    {
                        return Err(err());
                    }
                    let epoch = epoch.parse::<i32>().map_err(|_| err())? as i64;
                    let earliest = parse(lo)? as i64;
                    let latest = parse(hi)? as i64;
                    if latest < earliest {
                        return Err(err());
                    }
                    links.push(Link {
                        name: name.to_string(),
                        epoch,
                        earliest,
                        latest,
                    });
                }
                [key, val]
                    if matches!(
                        *key,
                        "jitter" | "fixed" | "step" | "commit" | "memory" | "phase" | "skew"
                    ) =>
                {
                    if map.insert(*key, parse(val)?).is_some() {
                        return Err(err());
                    }
                }
                _ => return Err(err()),
            }
        }
        let get = |k: &str| {
            map.get(k)
                .copied()
                .ok_or_else(|| format!("missing profile field '{k}'"))
        };
        let p = Self {
            jitter: get("jitter")?,
            fixed: get("fixed")?,
            step: get("step")?,
            commit: get("commit")?,
            memory: get("memory")?,
            phase: get("phase")?,
            skew: get("skew")?,
            links,
        };
        if p.step == 0 || p.fixed == 0 || p.commit == 0 {
            return Err("positive fixed, step and commit bounds required".into());
        }
        if p.links.is_empty() && p.skew != 0 {
            return Err("local snapshots require skew 0".into());
        }
        Ok(p)
    }
}

/// Inclusive phase interval before clipping to a period or charging skew.
#[derive(Debug, PartialEq, Eq)]
pub struct Window {
    pub lower: i64,
    pub upper: i64,
    pub left: String,
    pub right: String,
}
impl Window {
    pub fn band(&self, period: u32, skew: u32) -> (i64, i64) {
        (
            (self.lower + skew as i64).max(0),
            (self.upper - skew as i64).min(period as i64 - 1),
        )
    }
    pub fn best(&self, period: u32) -> (i64, i64) {
        let x = (self.lower + (self.upper - self.lower).div_euclid(2)).clamp(0, period as i64 - 1);
        (x, (x - self.lower).min(self.upper - x))
    }
}

#[derive(Debug)]
pub struct Report {
    pub cost: i64,
    pub response: i64,
    pub window: Option<Window>,
    pub errors: Vec<String>,
}

/// Exact timing-only duration ceiling with the same period and slot price.
/// A zero result means no positive duration meets the requested budget.
pub(crate) fn duration_limit(p: u32, j: u32, c: i64, w: u32) -> i64 {
    let b = (i64::from(w) - c - i64::from(j)).max(0);
    let period = i64::from(p);
    b - (period - 1).min(b % period + i64::from(j)).min(b)
}

/// Maximum instruction count for the unchanged port and timing assumptions,
/// allowing the start phase to move. Zero denotes no positive-length budget.
pub fn capacity(p: &Program, h: &Profile) -> usize {
    if p.clock().is_some_and(|j| h.jitter > j) {
        return 0;
    }
    let j = h.jitter as i64;
    let r = h.skew as i64;
    let mut ceiling = p.deadline as i64 - j;
    if p.release != crate::Release::Every {
        if !h.links.is_empty() || h.phase != 0 || h.skew != 0 {
            return 0;
        }
        ceiling = ceiling.min(i64::from(p.fresh) - j);
    }
    if h.links.is_empty() {
        ceiling = ceiling.min(p.fresh as i64);
    } else {
        let x = h
            .links
            .iter()
            .map(|l| l.epoch + l.latest + r)
            .max()
            .unwrap()
            .max(0);
        if x >= p.period as i64 {
            return 0;
        }
        for l in &h.links {
            if x + j + r >= l.epoch + p.period as i64 + l.earliest {
                return 0;
            }
            ceiling = ceiling.min(l.epoch + p.fresh as i64 - x - j - r);
        }
    }
    for block in &p.blocks {
        if let (Some(budget), Some(latency)) = (block.within, block.latency(p.period, h.jitter)) {
            ceiling = ceiling.min(i64::from(budget) - latency.span);
        }
    }
    let available = ceiling - h.fixed as i64 - h.commit as i64;
    (available.max(0) / h.step as i64).min(crate::core::SLOTS as i64) as usize
}

impl Report {
    pub fn require(&self) -> Check<()> {
        if self.errors.is_empty() {
            Ok(())
        } else {
            Err(self.errors.join("\n"))
        }
    }

    pub fn display(&self, p: &Program, h: &Profile) -> String {
        let mut s=format!("{} · {}\n{} instructions · {} B workspace / {} B\n{} us work + {} us jitter = {} us / {} us deadline\n{} us local slack · {} us freshness limit\n",
            p.name,if self.errors.is_empty(){"ADMITTED under assumptions"}else{"REJECTED"},p.code.len(),WORKSPACE,h.memory,self.cost,h.jitter,self.response,p.deadline,p.deadline as i64-self.response,p.fresh);
        if let Some(detail) = p.sharing_report() {
            s.push_str(&detail);
            s.push('\n');
        }
        if let Some(limit) = p.clock() {
            s.push_str(&format!(
                "Snapshot clock · {} us jitter limit · consecutive jobs · {} of 16 state cells\n",
                limit,
                p.states.len() + 2
            ));
            for block in &p.blocks {
                s.push_str(&block.describe());
                if let Some(latency) = block.latency(p.period, h.jitter) {
                    let budget = block.within.map_or(String::new(), |n| format!(" / {n} us"));
                    s.push_str(&format!(
                        "  First high to qualifying handoff · {} us{} · sustained input, successful scans\n  Witness · first offset {} us, intervening 0 us, job +{} offset {} us, work {} us\n",
                        latency.span+self.cost,budget,latency.first,latency.jobs,h.jitter,self.cost
                    ));
                    if let Some(w) = block.within {
                        let top = duration_limit(p.period, h.jitter, self.cost, w);
                        s.push_str(&format!(
                            "  Delay ceiling at this instruction count · {top} us (timing only)\n"
                        ));
                    }
                }
            }
        }
        if let Some(w) = &self.window {
            let (lo, hi) = w.band(p.period, h.skew);
            let (x, m) = w.best(p.period);
            let band = if lo <= hi {
                format!("[{lo}, {hi}]")
            } else {
                "empty".into()
            };
            s.push_str(&format!("Phase {} us · allowed {band} us at ±{} us\nBest phase {x} us · signed margin {m} us\nLimits from {} and {}\n",h.phase,h.skew,w.left,w.right));
        }
        match p.release{
            crate::Release::Every=>{
                if !p.functions.is_empty(){ s.push_str(&format!("Periodic release every {} us.\n",p.period)) }
                s.push_str(&format!("Timing ceiling with free phase · {} instructions\n",capacity(p,h)));
            }
            crate::Release::Call=>s.push_str("One invocation. The deadline runs from the call to handoff. No arrival or service rate is implied.\n"),
            crate::Release::Sporadic=>s.push_str(&format!("Sporadic input · at least {} us between arrivals. Include dispatch and interference in the jitter bound.\n",p.period)),
        }
        for e in &self.errors {
            s.push_str(&format!("! {e}\n"));
        }
        s
    }
}

pub fn analyze(p: &Program, h: &Profile) -> Report {
    analyze_count(p, h, p.code.len())
}
pub(crate) fn analyze_count(p: &Program, h: &Profile, count: usize) -> Report {
    let cost = h.fixed as i64 + h.step as i64 * count as i64 + h.commit as i64;
    let j = h.jitter as i64;
    let response = j + cost;
    let mut errors = vec![];
    if p.release != crate::Release::Every {
        if !h.links.is_empty() || h.phase != 0 || h.skew != 0 {
            errors.push(
                "a call or sporadic entry needs zero phase, zero skew and no periodic links".into(),
            );
        }
        if response > i64::from(p.fresh) {
            errors.push("argument age from invocation exceeds the freshness bound".into());
        }
    }
    if let Some(limit) = p.clock().filter(|&j| h.jitter > j) {
        errors.push(format!(
            "host jitter {} us exceeds the task clock limit {limit} us",
            h.jitter
        ));
    }
    for block in &p.blocks {
        if let (Some(budget), Some(latency)) = (block.within, block.latency(p.period, h.jitter)) {
            if latency.span + cost > i64::from(budget) {
                errors.push(format!(
                    "{} qualifying handoff {} us exceeds within {} us",
                    block.name,
                    latency.span + cost,
                    budget
                ));
            }
        }
    }
    if response > p.deadline as i64 {
        errors.push("response exceeds deadline".into());
    }
    if WORKSPACE > h.memory as usize {
        errors.push("workspace exceeds memory budget".into());
    }
    if h.phase >= p.period {
        errors.push("phase outside period".into());
    }
    let mut window = None;
    if h.links.is_empty() {
        if cost > p.fresh as i64 {
            errors.push("local sample exceeds freshness limit".into());
        }
    } else {
        let mut w = Window {
            lower: i64::MIN,
            upper: i64::MAX,
            left: String::new(),
            right: String::new(),
        };
        for l in &h.links {
            let lo = l.epoch + l.latest;
            if lo > w.lower {
                w.lower = lo;
                w.left = format!("{} arrival", l.name);
            }
            for (hi, reason) in [
                (l.epoch + p.period as i64 + l.earliest - j - 1, "overwrite"),
                (l.epoch + p.fresh as i64 - response, "age"),
            ] {
                if hi < w.upper {
                    w.upper = hi;
                    w.right = format!("{} {reason}", l.name);
                }
            }
        }
        let (lo, hi) = w.band(p.period, h.skew);
        if lo > hi {
            errors.push("no common phase for the requested skew".into());
        } else if !(lo..=hi).contains(&(h.phase as i64)) {
            errors.push("configured phase outside admissible interval".into());
        }
        window = Some(w);
    }
    Report {
        cost,
        response,
        window,
        errors,
    }
}

#[cfg(test)]
mod tests {
    use super::duration_limit;

    #[test]
    fn inverse_matches_explicit_first_threshold_search() {
        for p in 1..=15_u32 {
            for j in 0..p {
                for cost in [1, 2, 9, 16] {
                    let mut allowed = vec![0; (5 * p + 1) as usize];
                    for d in 1..=5 * p {
                        // For each initial offset, delay the qualifying job
                        // with zero offsets, then take the latest final read.
                        let mut peak = 0;
                        for a in 0..=j {
                            let mut n = 1;
                            while n * p < d + a {
                                n += 1;
                            }
                            peak = peak.max(n * p + j + cost - a);
                        }
                        if let Some(value) = allowed.get_mut(peak as usize) {
                            *value = d;
                        }
                    }
                    let mut best = 0;
                    for (w, next) in allowed.into_iter().enumerate() {
                        best = best.max(next);
                        assert_eq!(
                            duration_limit(p, j, i64::from(cost), w as u32),
                            i64::from(best),
                            "{p} {j} {cost} {w}"
                        );
                    }
                }
            }
        }
    }
}
