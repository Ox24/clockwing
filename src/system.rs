//! Admission of periodic reservations, sporadic or mixed FIFO on one processor.
//! Service is constrained in every sliding window, including windows
//! spanning nominal releases. All deployment durations are in nanoseconds.
use crate::{
    analyze, compile,
    refine::{self, Bounds},
    wasm, Check, Profile, Program,
};
use std::fmt::Write;
mod fifo;
mod mixed;
pub use fifo::{Arrival, Dispatch, Fifo, Run};
pub use mixed::Witness;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Supply {
    width: u32,
    loss: u32,
}
impl Supply {
    pub fn new(width: u32, loss: u32) -> Check<Self> {
        if loss >= width {
            return Err("supply requires loss < window and a positive window".into());
        }
        Ok(Self { width, loss })
    }
    /// Least service in any interval of this length.
    pub fn minimum(self, length: u64) -> u64 {
        let w = u64::from(self.width);
        let b = u64::from(self.loss);
        length / w * (w - b) + (length % w).saturating_sub(b)
    }
    /// Time until the last charged nanosecond, starting in a full blackout.
    /// The product may exceed u64 on a manifest that will be rejected.
    pub fn latency(self, demand: u64) -> u128 {
        let b = u128::from(self.loss);
        let n = u128::from(demand);
        n + n.div_ceil(u128::from(self.width) - b) * b
    }
}

#[derive(Clone, Copy, Debug)]
pub struct Target {
    pub cpu: Supply,
    pub opcode: u32,
    pub entry: u32,
    pub exit: u32,
    pub memory: u32,
}

#[derive(Debug)]
pub struct Manifest {
    pub raw: String,
    pub target: Target,
    pub tasks: Vec<(String, String)>,
    setup: Option<u32>,
    mixed: bool,
}

fn number(n: &str) -> Check<u32> {
    n.parse()
        .map_err(|_| format!("expected an unsigned 32-bit integer, found {n}"))
}
fn file(s: &str, ext: &str) -> Check<String> {
    if s.starts_with('/')
        || s.len() > 255
        || !s.ends_with(ext)
        || !s
            .bytes()
            .all(|c| c.is_ascii_alphanumeric() || b"._-/".contains(&c))
        || s.split('/').any(str::is_empty)
    {
        return Err(format!("expected a relative {ext} path with ASCII letters, digits, dot, dash, slash or underscore"));
    }
    Ok(s.into())
}
impl Manifest {
    pub fn parse(raw: String) -> Check<Self> {
        if raw.len() > 16384 {
            return Err("system manifest exceeds 16384 bytes".into());
        }
        let mut lines = raw.split('\n').enumerate().filter_map(|(i, line)| {
            let parts = line
                .split('#')
                .next()
                .unwrap()
                .split_ascii_whitespace()
                .collect::<Vec<_>>();
            (!parts.is_empty()).then_some((i + 1, parts))
        });
        let mut header = || {
            lines
                .next()
                .map(|(_, row)| row)
                .ok_or("incomplete system header")
        };
        let (width, loss) = match header()?.as_slice() {
            ["supply", n, "loss", b] => (number(n)?, number(b)?),
            _ => return Err("expected supply WINDOW loss BLOCKED in nanoseconds".into()),
        };
        let (opcode, entry, exit) = match header()?.as_slice() {
            ["opcode", k, "entry", h, "exit", t] => (number(k)?, number(h)?, number(t)?),
            _ => {
                return Err(
                    "expected opcode PRICE entry PREPARE exit PUBLISH in nanoseconds".into(),
                )
            }
        };
        let memory = match header()?.as_slice() {
            ["memory", n] => number(n)?,
            _ => return Err("expected memory BYTES".into()),
        };
        if opcode == 0 {
            return Err("opcode cost must be positive".into());
        }
        let target = Target {
            cpu: Supply::new(width, loss)?,
            opcode,
            entry,
            exit,
            memory,
        };
        let mut tasks = Vec::new();
        for (i, row) in lines {
            match row.as_slice() {
                ["run", src, host] => tasks.push((file(src, ".cw")?, file(host, ".host")?)),
                _ => return Err(format!("line {i}: expected run PROGRAM.cw PROFILE.host")),
            }
        }
        if tasks.is_empty() || tasks.len() > 8 {
            return Err("a system needs 1 to 8 tasks".into());
        }
        let required = tasks.len() * 65536;
        if required > memory as usize {
            return Err(format!(
                "the direct modules need {required} bytes of linear memory, only {memory} declared"
            ));
        }
        Ok(Self {
            raw,
            target,
            tasks,
            setup: None,
            mixed: false,
        })
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Slot {
    pub period: u64,
    pub phase: u64,
    pub length: u64,
}

impl Slot {
    /// Earliest possible lag from a release of self to one of other.
    pub fn lag(self, other: Self) -> Check<u64> {
        Ok(self.residues(other)?.1 as u64)
    }
    fn residues(self, other: Self) -> Check<(i128, i128)> {
        let (mut a, mut b) = (self.period, other.period);
        if a == 0
            || b == 0
            || self.phase >= a
            || other.phase >= b
            || self.length == 0
            || other.length == 0
            || self.length > a
            || other.length > b
        {
            return Err("invalid periodic reservation".into());
        }
        while b != 0 {
            (a, b) = (b, a % b)
        }
        let g = i128::from(a);
        let offset = (i128::from(other.phase) - i128::from(self.phase)).rem_euclid(g);
        Ok((g, offset))
    }
    /// Signed minimum separation in ns across all pairs of releases.
    pub fn gap(self, other: Self) -> Check<i128> {
        let (g, offset) = self.residues(other)?;
        Ok((offset - i128::from(self.length)).min(g - offset - i128::from(other.length)))
    }
}

#[derive(Debug)]
pub struct Account {
    pub front: u64,
    pub back: u64,
    pub joint: u64,
    pub first_ns: u64,
    pub last_ns: u64,
    pub service_ns: u64,
    pub before_ns: u64,
    pub after_ns: u64,
    pub deadline_ns: u64,
    pub wake_ns: u64,
    pub slot: Slot,
}

impl Target {
    pub fn account(self, p: &Program, h: &Profile) -> Check<Account> {
        let b = Bounds::new(p, h)?;
        let work = analyze(p, h).cost as u64 * 1000;
        let wake_ns = u64::from(h.jitter) * 1000;
        let after_ns = u64::from(h.commit) * 1000;
        let before_ns = work - after_ns;
        let deadline_ns = u64::from(p.deadline) * 1000;
        if self.opcode == 0 {
            return Err("opcode cost must be positive".into());
        }
        // Count all 128 puts and gets. Per byte the proved transfer
        // limits are twelve and six operations, respectively.
        let price = u64::from(self.opcode);
        let front = u64::from(self.entry) + price * (12 * 128 + b.reachable_begin as u64);
        let back = u64::from(self.exit) + price * (6 * 128 + b.finish as u64);
        let joint =
            u64::from(self.entry) + u64::from(self.exit) + price * (18 * 128 + b.paired as u64);
        let check = |name: &str, demand: u64, cap: u64| -> Check<u64> {
            let available = self.cpu.minimum(cap);
            let delay = self.cpu.latency(demand);
            if demand > available {
                return Err(format!("{name} needs {demand} ns of CPU service, only {available} guaranteed in {cap} ns (deficit {} ns, response bound {delay} ns)",demand-available));
            }
            if delay == 0 || delay > cap.into() {
                return Err("inconsistent processor supply calculation".into());
            }
            let duration = delay as u64;
            if self.cpu.minimum(duration) < demand || self.cpu.minimum(duration - 1) >= demand {
                return Err("unconfirmed response boundary".into());
            }
            Ok(duration)
        };
        let first_ns = check("preparation", front, before_ns)?;
        let last_ns = check("publication", back, after_ns)?;
        let service_ns = check("whole job", joint, work)?;
        let slot = Slot {
            period: u64::from(p.period) * 1000,
            phase: u64::from(h.phase) * 1000,
            length: wake_ns + service_ns,
        };
        if slot.length > deadline_ns {
            return Err("worst-case response exceeds deadline".into());
        }
        Ok(Account {
            front,
            back,
            joint,
            first_ns,
            last_ns,
            service_ns,
            before_ns,
            after_ns,
            deadline_ns,
            wake_ns,
            slot,
        })
    }
}

#[derive(Debug)]
pub struct Job {
    pub source: String,
    pub profile: String,
    pub program: Program,
    pub host: Profile,
    pub guest: Vec<u8>,
    pub limits: Account,
}

#[derive(Debug)]
pub struct System {
    pub manifest: Manifest,
    pub jobs: Vec<Job>,
}

impl System {
    pub fn build(manifest: Manifest, read: impl FnMut(&str) -> Check<String>) -> Check<Self> {
        let system = Self::load_jobs(manifest, read)?;
        if system.manifest.setup.is_some() {
            system.fifo()?;
        }
        Ok(system)
    }

    fn load_jobs(manifest: Manifest, mut read: impl FnMut(&str) -> Check<String>) -> Check<Self> {
        let mut jobs: Vec<Job> = Vec::new();
        for (src, config) in &manifest.tasks {
            let source = read(src)?;
            let profile = read(config)?;
            let program = compile(&source).map_err(|e| format!("{src}: {e}"))?;
            if manifest.mixed {
                if program.release == crate::Release::Call {
                    return Err(format!(
                        "{src}: mixed requires every or sporadic, found an isolated call"
                    ));
                }
            } else if manifest.setup.is_some() {
                if program.release != crate::Release::Sporadic {
                    return Err(format!("{src}: events requires a sporadic entry"));
                }
            } else {
                program.require_periodic()?;
            }
            let host = Profile::parse(&profile).map_err(|e| format!("{config}: {e}"))?;
            let limits = manifest
                .target
                .account(&program, &host)
                .map_err(|e| format!("{src}: {e}"))?;
            for other in jobs.iter().filter(|_| manifest.setup.is_none()) {
                let gap = other.limits.slot.gap(limits.slot)?;
                if gap < 0 {
                    return Err(format!(
                        "reservation conflict between {} and {} (separation margin {gap} ns)",
                        other.program.name, program.name
                    ));
                }
            }
            let guest = wasm(&program, &host)?;
            jobs.push(Job {
                source,
                profile,
                program,
                host,
                limits,
                guest,
            });
        }
        if manifest.mixed
            && (!jobs
                .iter()
                .any(|j| j.program.release == crate::Release::Every)
                || !jobs
                    .iter()
                    .any(|j| j.program.release == crate::Release::Sporadic))
        {
            return Err("mixed requires at least one periodic and one sporadic entry".into());
        }
        Ok(Self { manifest, jobs })
    }

    pub fn report(&self) -> String {
        if let Some(setup) = self.manifest.setup {
            if self.manifest.mixed {
                return self.mixed_report(u64::from(setup));
            }
            return self.events_report(u64::from(setup));
        }
        let mut s = String::new();
        let m = self.manifest.target;
        writeln!(
            s,
            "Conditional schedule · {} periodic {} on one processor",
            self.jobs.len(),
            if self.jobs.len() == 1 {
                "task"
            } else {
                "tasks"
            }
        )
        .unwrap();
        writeln!(s,"Every {} ns: at most {} ns unavailable · {} ns per guest opcode · entry {} ns · exit {} ns",m.cpu.width,m.cpu.loss,m.opcode,m.entry,m.exit).unwrap();
        writeln!(
            s,
            "{} / {} bytes of guest linear memory · engine, stack and host are separate",
            self.jobs.len() * 65536,
            m.memory
        )
        .unwrap();
        for (i, j) in self.jobs.iter().enumerate() {
            let a = &j.limits;
            writeln!(
                s,
                "\nTask {i} · {} · task-{i}.wasm ({} bytes)",
                j.program.name,
                j.guest.len()
            )
            .unwrap();
            writeln!(
                s,
                "Release {} + k × {} ns · deadline {} ns after release",
                a.slot.phase, a.slot.period, a.deadline_ns
            )
            .unwrap();
            writeln!(
                s,
                "CPU demand ≤ {} ns preparation, {} ns publication, {} ns joint",
                a.front, a.back, a.joint
            )
            .unwrap();
            writeln!(
                s,
                "Elapsed ≤ {} / {} ns before gate, {} / {} ns after gate",
                a.first_ns, a.before_ns, a.last_ns, a.after_ns
            )
            .unwrap();
            writeln!(
                s,
                "Every response ≤ {} + {} = {} ns · deadline margin {} ns",
                a.wake_ns,
                a.service_ns,
                a.slot.length,
                a.deadline_ns - a.slot.length
            )
            .unwrap();
            for (k, peer) in self.jobs[..i].iter().enumerate() {
                writeln!(
                    s,
                    "Minimum separation from task {k}: {} ns",
                    peer.limits.slot.gap(a.slot).unwrap()
                )
                .unwrap();
            }
        }
        s.push_str("\nAssumes bounded wake-up and costs, one continuous service stream and no more than 128 byte accesses in each direction per job. Handoff is the endpoint. Use --verify or --check for machine checking.\n");
        s
    }
}

impl System {
    /// Compose the existing exact-file checks with the CPU and lane proofs.
    /// No source expression, comment or file name is spliced into Lean code.
    pub fn certificate(&self) -> Check<String> {
        self.script(None)
    }
    fn script(&self, witness: Option<&str>) -> Check<String> {
        use refine::origin::{bytes, library};
        const SPLIT: &str = "/- Clockwing instance follows. -/";
        let mut body = String::new();
        let mut shared = String::new();
        let mut bindings = Vec::new();
        let mut records = Vec::new();
        if self.jobs.len() != self.manifest.tasks.len() || self.jobs.is_empty() {
            return Err("incomplete system".into());
        }
        for (i, (j, (src, host))) in self.jobs.iter().zip(&self.manifest.tasks).enumerate() {
            let script = refine::attest(&j.program, &j.host, &j.source, &j.profile, &j.guest)?;
            let (prefix, instance) = script.split_once(SPLIT).ok_or("missing proof prefix")?;
            if i == 0 {
                shared.push_str(prefix)
            }
            if shared != prefix || instance.contains(SPLIT) {
                return Err("inconsistent proof library".into());
            }
            writeln!(body, "namespace Job{i}\n{instance}\nend Job{i}").unwrap();
            let paths = format!("({:?}, {:?})", src.as_bytes(), host.as_bytes());
            bindings.push(paths.clone());
            let slot = j.limits.slot;
            let cap = Bounds::new(&j.program, &j.host)?;
            if self.manifest.setup.is_some() {
                let phase = if self.manifest.mixed {
                    if j.program.release == crate::Release::Every {
                        format!(",some {}", slot.phase)
                    } else {
                        ",none".to_owned()
                    }
                } else {
                    String::new()
                };
                records.push(format!("def entry{i} : Handler := ⟨{paths}, Job{i}.Origin.source, Job{i}.Origin.profile,
    Job{i}.Delivery.published, ⟨{i},{},{},{},{}⟩, ⟨{},{},{}⟩{phase}⟩
theorem ready{i} : Ready settings.target entry{i} :=
  ready _ _ Job{i}.Origin.expected Job{i}.Origin.host Job{i}.Origin.from_source
    Job{i}.Origin.expansion Job{i}.Origin.configuration rfl rfl rfl rfl (by decide +kernel) (by decide +kernel)
#print axioms ready{i}
",slot.period,j.limits.deadline_ns,j.limits.wake_ns,j.limits.service_ns,
                    cap.reachable_begin,cap.finish,cap.paired));
                continue;
            }
            records.push(format!("def entry{i} : Entry := ⟨{paths}, Job{i}.Origin.source, Job{i}.Origin.profile,
    Job{i}.Delivery.published, ⟨{},{},{}⟩, ⟨{},{},{}⟩⟩
theorem ready{i} : Ready settings.target entry{i} :=
  ready _ _ Job{i}.Origin.expected Job{i}.Origin.host Job{i}.Origin.from_source
    Job{i}.Origin.expansion Job{i}.Origin.configuration rfl rfl rfl (by decide +kernel) (by decide +kernel)
#print axioms ready{i}
",slot.period,slot.phase,slot.length,cap.reachable_begin,cap.finish,cap.paired));
        }
        for module in [
            include_str!("../proofs/Supply.lean"),
            include_str!("../proofs/Clockwing/Dispatch.lean"),
            include_str!("../proofs/Lane.lean"),
            include_str!("../proofs/Clockwing/System.lean"),
        ] {
            library(&mut shared, module)
        }
        let queued = self.manifest.setup.is_some();
        if queued {
            library(&mut shared, include_str!("../proofs/Fifo.lean"));
            if self.manifest.mixed {
                library(&mut shared, include_str!("../proofs/Mixed.lean"));
                library(&mut shared, include_str!("../proofs/Clockwing/Mixed.lean"));
                if witness.is_some() {
                    library(&mut shared, include_str!("../proofs/Clockwing/Miss.lean"));
                }
            } else {
                library(&mut shared, include_str!("../proofs/Clockwing/Events.lean"));
            }
        }
        let mut out = shared;
        out.push_str("\n/- Clockwing system follows. -/\nset_option Elab.async false\n");
        out.push_str(&body);
        out.push_str("\nnamespace Deployment\n");
        if let Some(ns) = self.manifest.setup {
            let scope = if self.manifest.mixed {
                "ClockwingMixed"
            } else {
                "ClockwingEvents"
            };
            writeln!(out, "open {scope}\ndef setup : Nat := {ns}").unwrap();
        } else {
            out.push_str("open ClockwingSystem ClockwingLane\n");
        }
        out.push_str("set_option maxHeartbeats 32000000\nset_option maxRecDepth 50000\n");
        bytes(&mut out, "manifest", self.manifest.raw.as_bytes());
        let target = self.manifest.target;
        writeln!(
            out,
            "def settings : {}Config := ⟨⟨{},{},{},{},{}⟩,{},[{}]⟩",
            if queued { "ClockwingSystem." } else { "" },
            target.cpu.width,
            target.cpu.loss,
            target.opcode,
            target.entry,
            target.exit,
            target.memory,
            bindings.join(",\n")
        )
        .unwrap();
        out.push_str(&records.join("\n"));
        let names = (0..self.jobs.len())
            .map(|i| format!("entry{i}"))
            .collect::<Vec<_>>()
            .join(",");
        let (entry, settings) = if queued {
            ("Handler", "(setup,settings)")
        } else {
            ("Entry", "settings")
        };
        writeln!(
            out,
            "def entries : List {entry} := [{names}]
theorem parsed : load manifest = some {settings} := by decide +kernel
theorem every : ∀ task ∈ entries, Ready settings.target task := by
  intro task mem
  simp only [entries,List.mem_cons,List.not_mem_nil,or_false] at mem"
        )
        .unwrap();
        for i in 0..self.jobs.len() - 1 {
            writeln!(
                out,
                "  rcases mem with eq | mem\n  · subst task\n    exact ready{i}"
            )
            .unwrap()
        }
        writeln!(out, "  subst task\n  exact ready{}", self.jobs.len() - 1).unwrap();
        if let Some(trace) = witness {
            bytes(&mut out, "traceBytes", trace.as_bytes());
            out.push_str(
                "
theorem indexed : Indexed entries := by decide +kernel
theorem refuted : Miss.Refuted manifest traceBytes entries :=
  Miss.refuted _ _ _ _ _ parsed rfl (by decide +kernel) every indexed (by decide +kernel)

#print axioms parsed
#print axioms indexed
#print axioms refuted
end Deployment
",
            );
            return Ok(out);
        }
        if queued {
            let rule = if self.manifest.mixed {
                "mixed"
            } else {
                "events"
            };
            write!(
                out,
                "
theorem fifo : Layout setup entries := by decide +kernel
theorem deadlines : Verified manifest entries :=
  {rule} _ _ _ _ parsed rfl (by decide +kernel) every fifo

#print axioms parsed
#print axioms fifo
#print axioms deadlines
end Deployment
"
            )
            .unwrap();
            return Ok(out);
        }
        out.push_str(
            "
theorem no_overlap : separated (entries.map Entry.slot) = true := by decide +kernel
theorem deadlines : Verified manifest entries :=
  system _ _ _ parsed rfl (by decide +kernel) every no_overlap

#print axioms parsed
#print axioms no_overlap
#print axioms deadlines
end Deployment
",
        );
        Ok(out)
    }
}
