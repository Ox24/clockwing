//! Offline replay of timestamped process images. Text parsing, mapping and
//! diagnostic allocation belong to the development host, never to the task.
use crate::{
    analyze,
    core::{io::*, process::*, *},
    Check, Profile, Program,
};
use std::fmt::Write;

pub(crate) fn wire(s: &str) -> Option<Wire> {
    match s {
        "i16" => Some(Wire::I16),
        "i32" => Some(Wire::I32),
        _ => s
            .strip_prefix("bit")?
            .parse::<u8>()
            .ok()
            .filter(|n| *n < 8)
            .map(Wire::Bit),
    }
}
pub(crate) fn bytes(s: &str) -> Option<Vec<u8>> {
    if s.is_empty()
        || s.len() > 2 * DOMAIN_MAX
        || !s.len().is_multiple_of(2)
        || !s.bytes().all(|b| b.is_ascii_hexdigit())
    {
        return None;
    }
    (0..s.len())
        .step_by(2)
        .map(|p| u8::from_str_radix(&s[p..p + 2], 16).ok())
        .collect()
}

#[derive(Default)]
struct Capture {
    session: u32,
    sequence: u32,
    sampled_us: u64,
    bytes: Vec<u8>,
    health: Option<bool>,
}
impl Capture {
    fn parse(token: &str) -> Option<Self> {
        if token == "-" {
            return Some(Self::default());
        }
        if token == "!" {
            return Some(Self {
                health: Some(false),
                ..Self::default()
            });
        }
        let mut f = token.split('/');
        let packet = Self {
            session: f.next()?.parse().ok()?,
            sequence: f.next()?.parse().ok()?,
            sampled_us: f.next()?.parse().ok()?,
            bytes: bytes(f.next()?)?,
            health: Some(true),
        };
        f.next().is_none().then_some(packet)
    }
    fn packet(&self) -> Option<Packet<'_>> {
        Some(Packet {
            session: self.session,
            sequence: self.sequence,
            sampled_us: self.sampled_us,
            bytes: &self.bytes,
            healthy: self.health?,
        })
    }
}

pub fn bus(p: &Program, h: &Profile, text: &str) -> Check<String> {
    analyze(p, h).require()?;
    if h.links.is_empty() {
        return Err("bus replay needs a profile with named links".into());
    }
    if text.len() > 1024 * 1024 {
        return Err("capture exceeds 1 MiB".into());
    }
    let task = p.bind(h)?;
    let mut machine = Machine::new(&task);
    let mut inputs = vec![None; p.inputs.len()];
    let mut outputs = Vec::new();
    let mut width = None;
    let mut rows = Vec::new();
    for (i, line) in text.lines().enumerate() {
        let cols: Vec<_> = line.split('#').next().unwrap().split_whitespace().collect();
        if cols.is_empty() {
            continue;
        }
        let err = || {
            format!(
                "bus line {} — invalid or duplicate mapping or malformed scan",
                i + 1
            )
        };
        match cols.as_slice() {
            ["domain", n] if width.is_none() && rows.is_empty() => {
                width = Some(n.parse::<usize>().map_err(|_| err())?);
            }
            ["read", name, link, offset, kind] if rows.is_empty() => {
                let idx = p
                    .inputs
                    .iter()
                    .position(|(s, _)| s == name)
                    .ok_or_else(err)?;
                let q = p.inputs[idx].1;
                let source = h
                    .links
                    .iter()
                    .position(|l| l.name == *link)
                    .ok_or_else(err)? as u8;
                let offset = offset.parse::<u16>().map_err(|_| err())?;
                let wire = wire(kind).ok_or_else(err)?;
                let size = match wire {
                    Wire::Bit(_) => 1,
                    Wire::I16 => 2,
                    Wire::I32 => 4,
                };
                if inputs[idx].is_some()
                    || q.bit != matches!(wire, Wire::Bit(_))
                    || offset as usize + size > DOMAIN_MAX
                {
                    return Err(err());
                }
                inputs[idx] = Some(Field {
                    source,
                    offset,
                    wire,
                });
            }
            ["write", name, offset, kind] if rows.is_empty() => {
                let logical = p
                    .outputs
                    .iter()
                    .find(|(s, _)| s == name)
                    .ok_or_else(err)?
                    .1
                    .at;
                outputs.push(Destination {
                    logical,
                    offset: offset.parse().map_err(|_| err())?,
                    wire: wire(kind).ok_or_else(err)?,
                });
            }
            ["scan", rest @ ..] if rest.len() == 5 + h.links.len() => rows.push((i + 1, cols)),
            _ => return Err(err()),
        }
    }
    let inputs = inputs
        .into_iter()
        .collect::<Option<Vec<_>>>()
        .ok_or("unmapped task input")?;
    let width = width.ok_or("missing output domain size")?;
    let plan =
        OutputPlan::new(&task, width, &outputs).map_err(|e| format!("output mapping — {e:?}"))?;
    if rows.is_empty() {
        return Err("empty capture".into());
    }
    let mut shadow = vec![0; width];
    let mut last = None::<(u32, u64)>;
    let mut report = String::from("cycle fault detail age_us image\n");
    for (line, cols) in rows {
        let err = || format!("bus line {line} — invalid time, session, frame or domain bytes");
        let cycle = cols[1].parse::<u64>().map_err(|_| err())?;
        let expected = cycle as u32;
        let session = cols[2].parse::<u32>().map_err(|_| err())?;
        let start = cols[3].parse::<u32>().map_err(|_| err())?;
        let elapsed = cols[4].parse::<u32>().map_err(|_| err())?;
        let base = bytes(cols[5])
            .filter(|b| b.len() == width)
            .ok_or_else(err)?;
        let epoch = cycle.checked_mul(p.period as u64).ok_or_else(err)?;
        let now = epoch
            .checked_add(h.phase as u64 + start as u64)
            .ok_or_else(err)?;
        let packets = cols[6..]
            .iter()
            .map(|s| Capture::parse(s))
            .collect::<Option<Vec<_>>>()
            .ok_or_else(err)?;
        let mut detail = match last {
            Some((s, _)) if s != session => "Restart",
            Some((_, n)) if n.checked_add(1) != Some(cycle) => "Gap",
            _ if start > h.jitter => "Jitter",
            _ => "-",
        }
        .to_string();
        last = Some((session, cycle));
        let host_bad = detail != "-";
        let mut frames = Vec::with_capacity(h.links.len());
        for (i, link) in h.links.iter().enumerate() {
            let nominal_us = epoch.checked_add_signed(link.epoch).ok_or_else(err)?;
            let info = Expected {
                session,
                sequence: expected,
                nominal_us,
                read_us: now,
                skew_us: h.skew,
            };
            match receive(packets[i].packet(), info) {
                Ok(frame) => frames.push(frame),
                Err(fault) => {
                    if detail == "-" {
                        detail = format!("{}.{fault:?}", link.name);
                    }
                    frames.push(Frame {
                        bytes: &packets[i].bytes,
                        sequence: packets[i].sequence,
                        age: 0,
                        valid: fault == LinkFault::Sequence,
                    });
                }
            }
        }
        let (input, mut stamp) = snapshot(&task, expected, start, &frames, &inputs);
        stamp.invalid |= host_bad;
        if stamp.invalid && detail == "-" {
            detail = "ShortFrame".into();
        }
        let age = if stamp.invalid || expected != stamp.sequence {
            "-".to_string()
        } else {
            stamp.age.to_string()
        };
        let result = machine.prepare(&task, &input, stamp).finish(elapsed);
        plan.stage(result.output, &base, &mut shadow)
            .map_err(|e| format!("bus line {line} — stage {e:?}"))?;
        write!(report, "{cycle} {:?} {detail} {age} ", result.fault).unwrap();
        for b in &shadow {
            write!(report, "{b:02x}").unwrap();
        }
        report.push('\n');
    }
    Ok(report)
}
