//! Model a sequence of typed calls with optional explicit timing stamps.
//! The checker runs on the host. A browser can drive the separately
//! generated guest using these frames and compare every observable byte.
use super::{arguments, show, *};
use crate::{analyze, Profile};
use std::fmt::Write;

#[derive(Debug)]
pub struct Simulation {
    /// One readable line per invocation, including the fallback on a fault.
    pub summary: String,
    /// TSV: six ABI fields, status, input/output images and summary.
    pub frames: String,
}

fn request<'a>(line: &'a str, i: u32, host: &Profile, gate: u32) -> Check<([u32; 6], &'a str)> {
    let Some((head, expr)) = line.split_once('|') else {
        return Ok(([i, i, 1, 0, host.jitter, gate], line));
    };
    let mut fields = head.split_whitespace();
    let mut stamp = [0; 6];
    for slot in &mut stamp {
        *slot = fields.next().and_then(|s| s.parse().ok()).ok_or(
            "expected six unsigned fields before | (expected sequence valid age start gate)",
        )?;
    }
    if fields.next().is_some() || stamp[2] > 1 {
        return Err("expected sequence valid(0 or 1) age start gate | call".into());
    }
    Ok((stamp, expr.trim()))
}

pub fn simulate(src: &str, host: &Profile, calls: &str) -> Check<Simulation> {
    if calls.len() > 256 * 1024 {
        return Err("simulation input exceeds 256 KiB".into());
    }
    let module = parse::program(src)?;
    let entry = module
        .entry
        .as_ref()
        .ok_or("simulation needs a timed entry — use eval for a library")?;
    let p = lower::expand(&module, entry)?;
    let function = module
        .functions
        .iter()
        .find(|f| f.name == entry.name)
        .ok_or("missing entry function")?;
    let task = p.bind(host)?;
    let gate = u32::try_from(analyze(&p, host).response - i64::from(host.commit))
        .map_err(|_| "invalid bound")?;
    let mut machine = Machine::new(&task);
    let mut summary = String::new();
    let mut frames = String::new();
    let mut i = 0;
    for (row, line) in calls.lines().enumerate() {
        let line = line.split("//").next().unwrap().trim();
        if line.is_empty() {
            continue;
        }
        if i >= 4096 {
            return Err("simulation limit is 4,096 calls".into());
        }
        let at = |why: String| format!("simulation line {} — {why}", row + 1);
        let ([expected, sequence, valid, age, start, gate], expr) =
            request(line, i, host, gate).map_err(at)?;
        let (name, args) = parse::invocation(&module, expr).map_err(at)?;
        if name != entry.name {
            return Err(at(format!("expected a call to entry '{}'", entry.name)));
        }
        let image = p
            .image(&arguments(function, &args).map_err(at)?)
            .map_err(at)?;
        let frame = machine
            .prepare(
                &task,
                &image,
                Stamp {
                    expected,
                    sequence,
                    invalid: valid == 0,
                    age,
                    start,
                },
            )
            .finish(gate);
        let mut vals = p.outputs.iter().map(|(_, port)| port.read(frame.output));
        let result = show(&function.output, &mut vals);
        let outcome = if frame.fault == Fault::Ok {
            "Ok".to_string()
        } else {
            format!("{:?} (fallback, state reset)", frame.fault)
        };
        i += 1;
        let s = format!("{i} · {outcome} · {result}");
        writeln!(summary, "{s}").unwrap();
        write!(
            frames,
            "{expected}\t{sequence}\t{valid}\t{age}\t{start}\t{gate}\t{}",
            frame.fault as u8
        )
        .unwrap();
        for bytes in [&image, frame.output] {
            frames.push('\t');
            for b in bytes {
                write!(frames, "{b:02x}").unwrap();
            }
        }
        writeln!(frames, "\t{s}").unwrap();
        if frames.len() > 8 * 1024 * 1024 {
            return Err("simulation output exceeds 8 MiB".into());
        }
    }
    if i == 0 {
        return Err("expected at least one entry call".into());
    }
    summary.pop();
    frames.pop();
    Ok(Simulation { summary, frames })
}
