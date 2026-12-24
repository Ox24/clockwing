//! Host-side observation log. All allocation and presentation are offline.
//! Driver and device times have already been placed on one monotonic axis.
use super::Domain;
use crate::{
    core::{
        domain::{Health, Id, Snapshot, Source, Stop},
        Fault,
    },
    Check,
};
use std::fmt::Write;

pub const HEADER:&str="session,job,rx_session,rx_job,read_ns,gate_ns,handoff_ns,arrival_ns,latch_ns,stations,wc,link,complete,operational,synced,coherent,domain,sources";
const COLUMNS:&str="session,job,offer,detail,shadow,handoff,transport,latch,selection,selected_session,selected_job,selected_status,selected_image,response_ns,age_upper_ns,marker,issues";

struct Row {
    id: Id,
    rx: Id,
    read: u64,
    gate: u64,
    handoff: Option<u64>,
    arrival: Option<u64>,
    event: u64,
    health: Health,
    bytes: Vec<u8>,
    sources: Vec<Source>,
}

fn bit(s: &str) -> Option<bool> {
    match s {
        "1" => Some(true),
        "0" => Some(false),
        _ => None,
    }
}

fn tick(s: &str) -> Option<Option<u64>> {
    if s == "-" {
        Some(None)
    } else {
        Some(Some(s.parse().ok()?))
    }
}

fn tag(s: &str) -> Option<Source> {
    let mut it = s.split('/');
    let session = it.next()?.parse().ok()?;
    let job = it.next()?.parse().ok()?;
    let nominal_ns = it.next()?.parse().ok()?;
    let healthy = bit(it.next()?)?;
    it.next().is_none().then_some(Source {
        id: Id { session, job },
        nominal_ns,
        healthy,
    })
}

fn parse(line: &str) -> Option<Row> {
    let v = line.split(',').collect::<Vec<_>>();
    if v.len() != 18 {
        return None;
    }
    let id = Id {
        session: v[0].parse().ok()?,
        job: v[1].parse().ok()?,
    };
    let rx = Id {
        session: v[2].parse().ok()?,
        job: v[3].parse().ok()?,
    };
    let read = v[4].parse().ok()?;
    let gate = v[5].parse().ok()?;
    let handoff = tick(v[6])?;
    let arrival = tick(v[7])?;
    let event = v[8].parse().ok()?;
    let health = Health {
        stations: v[9].parse().ok()?,
        working_counter: v[10].parse().ok()?,
        link_up: bit(v[11])?,
        complete: bit(v[12])?,
        all_operational: bit(v[13])?,
        synchronized: bit(v[14])?,
        coherent: bit(v[15])?,
    };
    let bytes = crate::bus::bytes(v[16])?;
    let sources = if v[17] == "-" {
        Vec::new()
    } else {
        v[17]
            .split('|')
            .take(33)
            .map(tag)
            .collect::<Option<Vec<_>>>()?
    };
    if sources.len() > 32 {
        return None;
    }
    Some(Row {
        id,
        rx,
        read,
        gate,
        handoff,
        arrival,
        event,
        health,
        bytes,
        sources,
    })
}

fn hex(image: &[u8]) -> String {
    let mut buf = String::with_capacity(image.len() * 2);
    for b in image {
        write!(buf, "{b:02x}").unwrap();
    }
    buf
}

struct Record {
    id: Id,
    report: String,
    shadow: String,
    marker: Option<u8>,
    status: String,
    delivered: Option<u64>,
    latch: u64,
    origin: Option<i128>,
    issues: Vec<&'static str>,
}

fn observed_rows(text: &str) -> Check<Vec<Row>> {
    if text.len() > 4 * 1024 * 1024 {
        return Err("observation log exceeds 4 MiB".into());
    }
    let mut lines = text.lines();
    if lines.next() != Some(HEADER) {
        return Err(format!("expected this exact CSV header\n{HEADER}"));
    }
    let mut rows: Vec<Row> = Vec::new();
    for (i, line) in lines.enumerate() {
        if i >= 16384 {
            return Err("more than 16384 jobs".into());
        }
        let row =
            parse(line).ok_or_else(|| format!("observation line {} — malformed data", i + 2))?;
        if let Some(last) = rows.last() {
            if last.id.job.checked_add(1) != Some(row.id.job) || row.event <= last.event {
                return Err(format!(
                    "job {} — expected consecutive job numbers and increasing latch times",
                    row.id.job
                ));
            }
        }
        if let Some(a) = row.arrival {
            if row.handoff.is_none_or(|x| a < x) {
                return Err(format!(
                    "job {} — arrival needs a preceding handoff",
                    row.id.job
                ));
            }
        }
        rows.push(row);
    }
    if rows.is_empty() {
        return Err("empty observation log".into());
    }
    Ok(rows)
}

impl Domain<'_> {
    fn observe(&self, rows: Vec<Row>) -> Check<Vec<Record>> {
        let first = rows[0].id;
        let mut controller = self.bind()?.start(first);
        let mut session = first.session;
        let mut records = Vec::with_capacity(rows.len());
        let mut shadow = vec![0; self.width];
        let t = self.timing;
        for r in rows {
            let id = r.id;
            let bad = |reason: &str| format!("job {} — {reason}", id.job);
            if id.session != session {
                controller
                    .rearm(id)
                    .map_err(|_| bad("rearm requires a stop and an increased session"))?;
                session = id.session;
            }
            if controller.expected().is_some_and(|job| job != id) {
                return Err(bad("inconsistent release counter"));
            }
            let mut issues = Vec::new();
            let input = Snapshot {
                id: r.rx,
                read_ns: r.read,
                health: r.health,
                sources: &r.sources,
                domain: &r.bytes,
            };
            let mut image = "-".to_string();
            let mut marker = None;
            let mut origin = None;
            let mut handoff = "-".to_string();
            let mut detail = "-".to_string();
            let status;
            match controller.offer(input, &mut shadow, || r.gate) {
                Err(stop) => {
                    if r.handoff.is_some() {
                        return Err(bad("a stopped adapter cannot account for this handoff"));
                    }
                    status = "Stop".into();
                    detail = format!("{stop:?}");
                    issues.push("Stop");
                }
                Ok(offer) => {
                    status = format!("{:?}", offer.fault);
                    image = hex(&shadow);
                    marker = self.marker.map(|(i, b)| (shadow[usize::from(i)] >> b) & 1);
                    if let Some(why) = offer.rejected {
                        detail = format!("{why:?}");
                    }
                    if offer.fault == Fault::Ok {
                        origin = Some(
                            r.sources
                                .iter()
                                .map(|s| i128::from(s.nominal_ns) - 1000 * i128::from(self.h.skew))
                                .min()
                                .unwrap_or(i128::from(r.read)),
                        );
                    } else {
                        issues.push("Fallback");
                    }
                    let outcome = match r.handoff {
                        Some(ns) => controller.handed(id, ns),
                        None => {
                            controller.stop();
                            Err(Stop::MissingReceipt)
                        }
                    };
                    handoff = match outcome {
                        Ok(()) => "Ok".into(),
                        Err(err) => {
                            issues.push("Receipt");
                            format!("{err:?}")
                        }
                    };
                }
            }
            let wire = match (r.handoff, r.arrival) {
                (Some(sent), Some(got)) => {
                    let ns = i128::from(got) - i128::from(sent);
                    if ns < 1000 * i128::from(t.early) || ns > 1000 * i128::from(t.late) {
                        issues.push("Delay");
                        "Outside"
                    } else {
                        "Ok"
                    }
                }
                (Some(_), None) => {
                    issues.push("Lost");
                    "Lost"
                }
                _ => "-",
            };
            let cycle = i128::from(id.job) * i128::from(t.period) * 1000;
            let offset = i128::from(r.event) - cycle;
            let latch = if (offset - i128::from(t.target) * 1000).abs()
                > 1000 * i128::from(t.uncertainty)
            {
                issues.push("Sync");
                "Outside"
            } else {
                "Ok"
            };
            let report = format!(
                "{},{},{status},{detail},{image},{handoff},{wire},{latch}",
                id.session, id.job
            );
            records.push(Record {
                id,
                report,
                shadow: image,
                marker,
                status,
                delivered: r.arrival,
                latch: r.event,
                origin,
                issues,
            });
        }
        Ok(records)
    }

    /// Compare real arrival order, rather than assuming a FIFO. Any write
    /// inside the forbidden setup/hold interval invalidates this observation.
    /// No later frame simply means a one-slot register can retain the old one.
    pub fn replay(&self, text: &str, strict: bool) -> Check<String> {
        let records = self.observe(observed_rows(text)?)?;
        let mut arrivals = records
            .iter()
            .enumerate()
            .filter_map(|(i, r)| r.delivered.map(|a| (i128::from(a), i)))
            .collect::<Vec<_>>();
        arrivals.sort_unstable();
        let t = self.timing;
        let mut out = String::from(COLUMNS);
        out.push('\n');
        let mut failures = 0;
        for (n, row) in records.iter().enumerate() {
            let event = i128::from(row.latch);
            let mut issues = row.issues.clone();
            let count = arrivals.partition_point(|(a, _)| *a <= event - 1000 * i128::from(t.setup));
            let uncertain = arrivals
                .get(count)
                .is_some_and(|(a, _)| *a <= event + 1000 * i128::from(t.hold));
            let tied = count >= 2 && arrivals[count - 2].0 == arrivals[count - 1].0;
            let choice = if uncertain {
                "Aperture"
            } else if count == 0 {
                "Initial"
            } else if tied {
                "Tied"
            } else {
                let k = arrivals[count - 1].1;
                if k < n {
                    "Held"
                } else if k > n {
                    "Future"
                } else {
                    "Current"
                }
            };
            if choice != "Current" {
                issues.push(choice);
            }
            write!(out, "{},{choice},", row.report).unwrap();
            let mut observed = None;
            if uncertain || tied || count == 0 {
                out.push_str("-,-,-,-,-,-,");
            } else {
                let chosen = &records[arrivals[count - 1].1];
                observed = chosen.marker;
                let age = chosen.origin.map(|oldest| event - oldest);
                if age.is_some_and(|x| x > 1000 * i128::from(t.age)) {
                    issues.push("Age");
                }
                let response = event
                    - (i128::from(chosen.id.job) * i128::from(t.period) + i128::from(t.phase))
                        * 1000;
                if response > 1000 * i128::from(t.due) {
                    issues.push("Deadline");
                }
                if response < 0 || age.is_some_and(|x| x < 0) {
                    issues.push("Time");
                }
                let age = age.map_or_else(|| "-".into(), |x| x.to_string());
                write!(
                    out,
                    "{},{},{},{},{response},{age},",
                    chosen.id.session, chosen.id.job, chosen.status, chosen.shadow
                )
                .unwrap();
            }
            match (self.marker, observed) {
                (None, _) => out.push_str("-,"),
                (Some(_), None) => out.push_str("Unknown,"),
                (_, Some(bit)) if bit as u64 == row.id.job % 2 => out.push_str("Match,"),
                _ => {
                    out.push_str("Mismatch,");
                    issues.push("Marker");
                }
            }
            if issues.is_empty() {
                out.push_str("Ok\n");
            } else {
                failures += 1;
                writeln!(out, "{}", issues.join("|")).unwrap();
            }
        }
        if strict && failures != 0 {
            Err(format!(
                "{out}{failures} of {} events failed the observation audit",
                records.len()
            ))
        } else {
            Ok(out)
        }
    }
}
