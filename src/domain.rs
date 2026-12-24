//! A domain is an application-owned process image, a health contract and
//! one periodic output register. No bus-specific driver is linked here.
use crate::{
    analyze,
    core::{
        domain::{Config, Delay, Plan},
        io::{Field, Wire},
        process::Destination,
        Task,
    },
    Check, Profile, Program,
};
use std::fmt::Write;
mod proof;
mod replay;
pub use replay::HEADER;
mod timing;
pub use proof::OBLIGATIONS;
pub use timing::Timing;

pub struct Domain<'a> {
    p: &'a Program,
    h: &'a Profile,
    task: Task<'a>,
    width: usize,
    stations: u32,
    counter: u32,
    prep: u32,
    epochs: Vec<i32>,
    inputs: Vec<Field>,
    outputs: Vec<Destination>,
    marker: Option<(u16, u8)>,
    delays: Vec<Delay>,
    timing: Timing,
}

impl<'a> Domain<'a> {
    pub fn parse(p: &'a Program, h: &'a Profile, text: &str) -> Check<Self> {
        p.require_periodic()?;
        if text.len() > 32 * 1024 {
            return Err("domain layout exceeds 32 KiB".into());
        }
        let task = p.bind(h)?;
        let mut layout = None;
        let mut marker = None;
        let mut transport = None;
        let mut latch = None;
        let mut aperture = None;
        let mut limits = None;
        let mut inputs = vec![None; p.inputs.len()];
        let mut outputs = Vec::new();
        for (i, line) in text.lines().enumerate() {
            let v: Vec<_> = line.split('#').next().unwrap().split_whitespace().collect();
            let err = || {
                format!(
                    "domain line {} — unknown or duplicate field, bad port, source or number",
                    i + 1
                )
            };
            let num = |s: &str| s.parse::<u32>().map_err(|_| err());
            let pair =
                |a: &str, b: &str| -> Check<_> { Ok((i64::from(num(a)?), i64::from(num(b)?))) };
            let wire = |s: &str| crate::bus::wire(s).ok_or_else(err);
            match v.as_slice() {
                [] => (),
                ["marker", byte, kind] if marker.is_none() => {
                    let Wire::Bit(bit) = wire(kind)? else {
                        return Err(err());
                    };
                    marker = Some((byte.parse().map_err(|_| err())?, bit));
                }
                ["domain", width, stations, counter] if layout.is_none() => {
                    layout = Some((num(width)? as usize, num(stations)?, num(counter)?))
                }
                ["transport", min, max] if transport.is_none() => transport = Some(pair(min, max)?),
                ["latch", at, uncertainty] if latch.is_none() => {
                    latch = Some(pair(at, uncertainty)?)
                }
                ["aperture", setup, hold] if aperture.is_none() => {
                    aperture = Some(pair(setup, hold)?)
                }
                ["limits", due, age] if limits.is_none() => limits = Some(pair(due, age)?),
                ["read", name, link, addr, kind] => {
                    let k = p
                        .inputs
                        .iter()
                        .position(|(s, _)| s == name)
                        .ok_or_else(err)?;
                    let source = if h.links.is_empty() && *link == "local" {
                        0
                    } else {
                        h.links
                            .iter()
                            .position(|l| l.name == *link)
                            .ok_or_else(err)? as u8
                    };
                    if inputs[k]
                        .replace(Field {
                            source,
                            offset: addr.parse().map_err(|_| err())?,
                            wire: wire(kind)?,
                        })
                        .is_some()
                    {
                        return Err(err());
                    }
                }
                ["write", name, addr, kind] => {
                    let logical = p
                        .outputs
                        .iter()
                        .find(|(s, _)| s == name)
                        .ok_or_else(err)?
                        .1
                        .at;
                    outputs.push(Destination {
                        logical,
                        offset: addr.parse().map_err(|_| err())?,
                        wire: wire(kind)?,
                    });
                }
                _ => return Err(err()),
            }
        }
        let (width, stations, counter) =
            layout.ok_or("missing domain size, station count and working counter")?;
        let (early, late) = transport.ok_or("missing transport bounds")?;
        let (setup, hold) = aperture.ok_or("missing aperture")?;
        let (target, uncertainty) = latch.ok_or("missing latch")?;
        let (due, age) = limits.ok_or("missing limits")?;
        if early > late || due == 0 || age == 0 {
            return Err("require ordered transport delays and positive limits".into());
        }
        let inputs = inputs
            .into_iter()
            .collect::<Option<Vec<_>>>()
            .ok_or("missing input mapping")?;
        let report = analyze(p, h);
        let phase = i64::from(h.phase);
        let epochs = h
            .links
            .iter()
            .map(|l| i32::try_from(l.epoch).map_err(|_| "link epoch outside i32".to_string()))
            .collect::<Check<Vec<_>>>()?;
        let oldest = h
            .links
            .iter()
            .map(|l| l.epoch - i64::from(h.skew))
            .min()
            .unwrap_or(phase);
        let timing = Timing {
            period: i64::from(p.period),
            phase,
            response: report.response,
            oldest,
            early,
            late,
            setup,
            hold,
            target,
            uncertainty,
            due,
            age,
        };
        let prep = u32::try_from(report.cost - i64::from(h.commit))
            .map_err(|_| "invalid preparation allowance")?;
        let delays = p
            .blocks
            .iter()
            .filter_map(|b| match b.kind {
                crate::compiler::Kind::Delay { duration, .. } => Some(Delay {
                    source: b.source,
                    result: b.output,
                    duration_us: duration,
                    within_us: b.within,
                }),
                _ => None,
            })
            .collect();
        let value = Self {
            marker,
            delays,
            p,
            h,
            task,
            width,
            stations,
            counter,
            prep,
            epochs,
            inputs,
            outputs,
            timing,
        };
        value.plan()?;
        Ok(value)
    }

    pub fn timing(&self) -> Timing {
        self.timing
    }
    pub fn width(&self) -> usize {
        self.width
    }
    fn plan(&self) -> Check<Plan<'_>> {
        Plan::new(
            &self.task,
            Config {
                width: self.width,
                stations: self.stations,
                working_counter: self.counter,
                period: self.p.period,
                phase: self.h.phase,
                jitter: self.h.jitter,
                preparation: self.prep,
                skew: self.h.skew,
                epochs: &self.epochs,
                inputs: &self.inputs,
                outputs: &self.outputs,
                marker: self.marker,
                delays: &self.delays,
            },
        )
        .map_err(|v| format!("domain layout — {v:?}"))
    }

    /// Initialize once outside the periodic thread.
    pub fn bind(&self) -> Check<Plan<'_>> {
        self.timing.require()?;
        self.plan()
    }

    pub fn describe(&self) -> Check<String> {
        let mut s = format!(
            "{} · {} B domain · {} stations · expected working counter {}\n",
            self.p.name, self.width, self.stations, self.counter
        );
        if let Some((byte, bit)) = self.marker {
            writeln!(s, "Diagnostic marker · job parity at byte {byte} bit {bit}").unwrap();
        }
        s.push_str(&self.timing.report());
        self.timing
            .require()
            .map_err(|reason| format!("{s}{reason}"))?;
        Ok(s)
    }

    /// Close over the checked task, physical addresses and cost model. Emit
    /// integers and wire variants exclusively, never names from the layout.
    pub fn rust(&self) -> Check<String> {
        self.timing.require()?;
        let mut s = crate::rust(self.p, self.h)?;
        let kind = |w: Wire| format!("io::Wire::{w:?}");
        writeln!(
            s,
            "\n/// Checked image shape. Driver and clock evidence are external.
pub const DOMAIN_BYTES: usize = {};
pub const MARKER: Option<(u16,u8)> = {:?};
pub const SOURCE_COUNT: usize = {};
pub const STATIONS: u32 = {};
pub const WORKING_COUNTER: u32 = {};
pub const JITTER_US: u32 = {};
pub const PREPARE_US: u32 = {};
pub const LATCH_US: u32 = {};
pub const UNCERTAINTY_US: u32 = {};
pub fn device() -> core::result::Result<domain::Plan<'static>,process::MapFault> {{
    const INPUTS:&[io::Field]=&[",
            self.width,
            self.marker,
            self.epochs.len(),
            self.stations,
            self.counter,
            self.h.jitter,
            self.prep,
            self.timing.target,
            self.timing.uncertainty
        )
        .unwrap();
        for f in &self.inputs {
            writeln!(
                s,
                "        io::Field{{source:{},offset:{},wire:{}}},",
                f.source,
                f.offset,
                kind(f.wire)
            )
            .unwrap();
        }
        writeln!(s, "    ];\n    const OUTPUTS:&[process::Destination]=&[").unwrap();
        for f in &self.outputs {
            writeln!(
                s,
                "        process::Destination{{logical:{},offset:{},wire:{}}},",
                f.logical,
                f.offset,
                kind(f.wire)
            )
            .unwrap();
        }
        writeln!(s, "    ];\n    const DELAYS:&[domain::Delay]=&[").unwrap();
        for d in &self.delays {
            writeln!(
                s,
                "        domain::Delay{{source:{},result:{},duration_us:{},within_us:{:?}}},",
                d.source, d.result, d.duration_us, d.within_us
            )
            .unwrap();
        }
        writeln!(
            s,
            "    ];
    domain::Plan::new(&TASK,domain::Config{{
        width:DOMAIN_BYTES,stations:STATIONS,working_counter:WORKING_COUNTER,
        period:PERIOD,phase:PHASE,jitter:JITTER_US,preparation:PREPARE_US,skew:{},
        epochs:&{:?},inputs:INPUTS,outputs:OUTPUTS,delays:DELAYS,marker:MARKER
    }})
}}",
            self.h.skew, self.epochs
        )
        .unwrap();
        Ok(s)
    }
}
