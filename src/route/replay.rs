//! Offline replay. Construct events upstream first, then consume them
//! by arrival time. No network, hardware access, or real-time scheduling.
use super::lineage::{Sources, Tracker};
use super::model::{select, Route};
use crate::{
    core::{Fault, Machine, Stamp},
    Check,
};
use std::fmt::Write;

#[derive(Clone, Copy)]
struct Message {
    index: i64,
    origin: Option<i64>,
    dependencies: Sources,
    value: i32,
    arrive: i64,
}

fn index(x: Option<i64>) -> String {
    x.map_or_else(|| "-".to_owned(), |v| v.to_string())
}

pub fn replay(r: &Route, input: &str) -> Check<String> {
    trace(r, input, false)
}

/// The ordinary replay and the lineage report use the same release order,
/// selection, fault handling and actual machine outputs.
pub(super) fn trace(r: &Route, trace: &str, lineage: bool) -> Check<String> {
    let source = &r.nodes[0];
    let mut samples = vec![];
    for (i, s) in trace.lines().enumerate() {
        let v: Vec<_> = s.split('#').next().unwrap().split_whitespace().collect();
        let err = || {
            format!(
                "line {} — expected a source value and optional 'lost {}'",
                i + 1,
                source.program.name
            )
        };
        match &v[..] {
            [] => (),
            [n] => samples.push((n.parse::<i32>().map_err(|_| err())?, false)),
            [n, "lost", name] if *name == source.program.name => {
                samples.push((n.parse::<i32>().map_err(|_| err())?, true))
            }
            _ => return Err(err()),
        }
        if samples.len() > 100_000 {
            return Err("more than 100000 samples".into());
        }
    }
    if samples.is_empty() {
        return Err("empty source trace".into());
    }
    let horizon = samples.len() as i64 * source.clock.period;
    let mut remaining = 100_000;
    let mut upstream: Vec<Message> = vec![];
    let mut csv = String::from("node,job,nominal_us,expected,received,origin,guard_age_us,actual_age_us,status,output,dropped");
    if lineage {
        csv.push_str(",read_us,handoff_us,oldest_input,newest_input,oldest_age_us,newest_age_us");
    }
    csv.push('\n');
    for (i, node) in r.nodes.iter().enumerate() {
        let c = node.clock;
        let task = node.program.bind(&node.host)?;
        let mut vm = Machine::new(&task);
        let mut tracker = Tracker::default();
        let mut events = vec![];
        let mut cursor = 0;
        let mut latest: Option<Message> = None;
        let mut k = 0;
        while c.release(k) < horizon {
            if remaining == 0 {
                return Err("replay exceeds 100000 total jobs".into());
            }
            remaining -= 1;
            // Put the sensor at its earliest release and every other node at
            // its latest read. Consume full work and transmission budgets.
            let nominal = c.release(k);
            let start = if i == 0 { 0 } else { c.jitter };
            let read = nominal + if i == 0 { -c.error } else { c.error + start };
            let cost = c.response - c.jitter;
            let handoff = read + cost;
            let mut stamp = Stamp {
                start: start as u32,
                ..Stamp::default()
            };
            let (value, lost, expected, received, origin) = if i == 0 {
                let (v, drop) = samples[k as usize];
                (v, drop, None, None, Some(k))
            } else {
                let link = r.wires[i - 1];
                let sender = r.nodes[i - 1].clock;
                let wanted = select(sender, c, link, nominal).index;
                while cursor < upstream.len() && upstream[cursor].arrive <= read {
                    latest = Some(upstream[cursor]);
                    cursor += 1;
                }
                stamp.expected = wanted as u32;
                stamp.invalid = wanted < 0 || latest.is_none_or(|m| m.origin.is_none());
                let message = latest.map(|m| m.index);
                stamp.sequence = message.unwrap_or(0) as u32;
                let origin = latest.filter(|m| m.index == wanted).and_then(|m| m.origin);
                if let Some(q) = origin {
                    stamp.age =
                        u32::try_from(read - (source.clock.release(q) - source.clock.error))
                            .map_err(|_| "age outside u32 range")?;
                }
                (
                    latest.map_or(0, |m| m.value),
                    false,
                    Some(wanted),
                    message,
                    origin,
                )
            };
            // A fast producer can advance several times between consumer
            // jobs. Check its selected generation above, but advance a
            // clock-aware machine by *local* jobs. Preserve any mismatch.
            if node.program.clock().is_some() {
                let matched = stamp.expected == stamp.sequence;
                let ticket = u32::try_from(k).map_err(|_| "local job exhausted")?;
                stamp.expected = ticket;
                stamp.sequence = if matched { ticket } else { !ticket };
            }
            let image = node.program.image(&[value])?;
            let elapsed = (start + cost - i64::from(task.commit)) as u32;
            let res = vm.prepare(&task, &image, stamp).finish(elapsed);
            let accepted = if res.fault == Fault::Ok { origin } else { None };
            if res.fault == Fault::Ok && accepted.is_none() {
                return Err("accepted scan has no source".into());
            }
            let out = node.program.outputs[0].1.read(res.output);
            let guarded = origin.map(|_| i64::from(stamp.age) + cost);
            let actual = origin.map(|q| handoff - (source.clock.release(q) - source.clock.error));
            if let (Some(a), Some(g)) = (actual, guarded) {
                if a > g || (res.fault == Fault::Ok && g > c.fresh) {
                    return Err("age bound violated during replay".into());
                }
            }
            let dependencies = if lineage {
                let input = match (i, latest) {
                    (0, _) => Sources::sample(k),
                    (_, Some(link)) => link.dependencies,
                    _ => Sources::default(),
                };
                tracker.observe(&node.program, input, res.fault)
            } else {
                Sources::default()
            };
            write!(
                csv,
                "{},{k},{nominal},{},{},{},{},{},{:?},{out},{}",
                node.program.name,
                index(expected),
                index(received),
                index(origin),
                index(guarded),
                index(actual),
                res.fault,
                u8::from(lost)
            )
            .unwrap();
            if lineage {
                write!(csv, ",{read},{handoff}").unwrap();
                if let Some((lo, hi)) = dependencies.endpoints() {
                    let age = |j| handoff - (source.clock.release(j) - source.clock.error);
                    write!(csv, ",{lo},{hi},{},{}", age(lo), age(hi)).unwrap();
                } else {
                    csv.push_str(",-,-,-,-");
                }
            }
            csv.push('\n');
            if !lost && i < r.wires.len() {
                events.push(Message {
                    index: k,
                    origin: accepted,
                    dependencies,
                    value: out,
                    arrive: handoff + r.wires[i].max,
                });
            }
            k += 1;
        }
        upstream = events;
    }
    Ok(csv)
}
