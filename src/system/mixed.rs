//! Periodic and sporadic jobs on one FIFO processor. ClockwingMixed in
//! proofs/Mixed.lean proves the per-job sum for all legal prefixes.
use super::{fifo::trace_rows, Arrival, Check, Job, Manifest, System};
use crate::Release;
use std::fmt::Write;

#[derive(Debug)]
pub(super) struct Releases {
    mixed: bool,
    last: [Option<u64>; 8],
    through: Option<u64>,
}

impl Releases {
    pub(super) fn new(mixed: bool) -> Self {
        Self {
            mixed,
            last: [None; 8],
            through: None,
        }
    }

    // Use a wider counter so a next release beyond u64::MAX never wraps
    // around and becomes a fictitious release at the start of the replay.
    fn next(&self, job: &Job, i: usize) -> u128 {
        let slot = job.limits.slot;
        self.last[i].map_or(u128::from(slot.phase), |t| {
            u128::from(t) + u128::from(slot.period)
        })
    }

    pub(super) fn check(&self, jobs: &[Job], arrival: Arrival) -> Check<()> {
        let Arrival {
            handler: i,
            release,
            ..
        } = arrival;
        let job = jobs.get(i).ok_or("unknown handler index")?;
        if self.through.is_some_and(|t| release < t) {
            return Err("arrivals must be in nondecreasing order".into());
        }
        if self.mixed {
            for (k, task) in jobs.iter().enumerate() {
                if task.program.release == Release::Every {
                    let required = self.next(task, k);
                    if required < u128::from(release) {
                        return Err(format!(
                            "missing periodic release of job {k} at {required} ns"
                        ));
                    }
                    if k == i && required != u128::from(release) {
                        return Err(format!(
                            "periodic job {k} must arrive at {required} ns, received {release} ns"
                        ));
                    }
                }
            }
        }
        let gap = job.limits.slot.period;
        if let Some(t) = self.last[i] {
            if release - t < gap {
                return Err(format!(
                    "handler {i} arrived {} ns too early for its {gap} ns minimum gap",
                    gap - (release - t)
                ));
            }
        }
        Ok(())
    }

    pub(super) fn accept(&mut self, arrival: Arrival) {
        self.last[arrival.handler] = Some(arrival.release);
        self.through = Some(arrival.release);
    }
    pub(super) fn complete(&self, jobs: &[Job]) -> Check<()> {
        if let Some(t) = self.through.filter(|_| self.mixed) {
            for (i, job) in jobs.iter().enumerate() {
                if job.program.release == Release::Every && self.next(job, i) <= u128::from(t) {
                    return Err(format!(
                        "missing periodic release of job {i} at {} ns before end of trace",
                        self.next(job, i)
                    ));
                }
            }
        }
        Ok(())
    }
}

/// A counterexample candidate is a distinct type. It cannot be used to
/// simulate an admitted schedule or emit a positive deployment certificate.
#[derive(Debug)]
pub struct Witness {
    system: System,
    trace: String,
    report: String,
}
impl Witness {
    pub fn report(&self) -> &str {
        &self.report
    }
    pub fn jobs(&self) -> &[Job] {
        &self.system.jobs
    }
    pub fn certificate(&self) -> Check<String> {
        self.system.script(Some(&self.trace))
    }
}

impl System {
    /// Each row charges the arriving job, then the maximum contribution
    /// from every other stream. At most eight bounded charges fit in u64.
    pub(super) fn interference(&self, i: usize, setup: u64) -> Check<[u64; 8]> {
        let mut charges = [0; 8];
        let f = &self.jobs[i];
        for (k, x) in self.jobs.iter().enumerate() {
            let cost = setup + x.limits.service_ns;
            charges[k] = if k == i {
                cost
            } else {
                let lag =
                    if f.program.release == Release::Every && x.program.release == Release::Every {
                        x.limits.slot.lag(f.limits.slot)?
                    } else {
                        0
                    };
                cost.min(x.limits.slot.length.saturating_sub(lag))
            };
        }
        Ok(charges)
    }

    pub(super) fn mixed_report(&self, setup: u64) -> String {
        let n = self.jobs.len();
        let m = self.manifest.target;
        let mut out = format!("Conditional mixed FIFO guarantee · {n} jobs on one processor\n");
        writeln!(out,"Setup ≤ {setup} ns per arrival · unavailable ≤ {} in every {} ns · opcode {} ns · entry {} ns · exit {} ns",m.cpu.loss,m.cpu.width,m.opcode,m.entry,m.exit).unwrap();
        writeln!(
            out,
            "{} / {} bytes of guest linear memory · capacity {n} jobs including the running job",
            n * 65536,
            m.memory
        )
        .unwrap();
        out.push_str(
            "Host, queue, stack and engine memory are separate. Times are integer nanoseconds.\n",
        );
        for (i, job) in self.jobs.iter().enumerate() {
            let a = &job.limits;
            let charges = self.interference(i, setup).expect("checked release grids");
            let r: u64 = charges.iter().sum();
            writeln!(
                out,
                "\nJob {i} · {} · task-{i}.wasm ({} bytes)",
                job.program.name,
                job.guest.len()
            )
            .unwrap();
            if job.program.release == Release::Every {
                writeln!(
                    out,
                    "Periodic every {} ns from {} ns",
                    a.slot.period, a.slot.phase
                )
                .unwrap();
            } else {
                writeln!(out, "Sporadic with minimum gap {} ns", a.slot.period).unwrap();
            }
            writeln!(
                out,
                "CPU demand ≤ {} ns preparation, {} ns publication, {} ns joint",
                a.front, a.back, a.joint
            )
            .unwrap();
            writeln!(
                out,
                "Elapsed ≤ {} / {} ns before gate, {} / {} ns after gate",
                a.first_ns, a.before_ns, a.last_ns, a.after_ns
            )
            .unwrap();
            writeln!(
                out,
                "Charges in job order (ns) {:?} · includes own setup and service",
                &charges[..n]
            )
            .unwrap();
            writeln!(
                out,
                "Start ≤ {} / {} ns · service ≤ {} ns",
                r - a.service_ns,
                a.wake_ns,
                a.service_ns
            )
            .unwrap();
            writeln!(
                out,
                "Response ≤ {r} / {} ns · deadline margin {} ns",
                a.deadline_ns,
                a.deadline_ns - r
            )
            .unwrap();
        }
        out.push_str("\nAssumes exact local periodic releases, stated minimum gaps, FIFO order with arbitrary ties, bounded setup without extra idle time, processor service and operation prices. Up to 128 byte accesses in each direction per job. Handoff is the endpoint. Use --verify or --check for machine checking.\n");
        out
    }

    /// Check a concrete ordering on a locally valid system, including
    /// systems that fail the sufficient admission rule. The witness chooses
    /// the allowed setup duration on every dispatch. It does not need the
    /// service upper bound to be attainable. No admission artifact is issued.
    pub fn witness(
        manifest: Manifest,
        read: impl FnMut(&str) -> Check<String>,
        text: &str,
    ) -> Check<Witness> {
        if text.len() > 16384 {
            return Err("witness trace exceeds 16384 bytes".into());
        }
        if !manifest.mixed {
            return Err("a setup witness requires a mixed manifest".into());
        }
        let setup = u128::from(manifest.setup.ok_or("expected setup")?);
        let system = Self::load_jobs(manifest, read)?;
        let mut releases = Releases::new(true);
        let mut ready = 0u128;
        let mut miss = None;
        for (index, row) in trace_rows(text).enumerate() {
            if index >= 128 {
                return Err("a witness can include at most 128 releases".into());
            }
            let (line, a) = row?;
            if a.actual.is_some() {
                return Err(format!("line {line}: a witness requires only RELEASE JOB"));
            }
            releases
                .check(&system.jobs, a)
                .map_err(|why| format!("line {line}: {why}"))?;
            releases.accept(a);
            let i = a.handler;
            let t = u128::from(a.release);
            // A u64 stamp plus at most 128 u32 charges fits in u128.
            ready = ready.max(t) + setup;
            let bound = u128::from(system.jobs[i].limits.deadline_ns);
            if ready > t + bound && miss.is_none() {
                miss=Some(format!("Deadline miss in the mixed FIFO model · job {i} at {t} ns (line {line})\nAt {setup} ns setup on each dispatch, job {i} starts no earlier than {ready} ns. Its deadline is {} ns. Setup alone forces at least {} ns of lateness, even with zero service time.\nThis legal release trace and allowed setup choice refute a guarantee for all executions under the stated assumptions.",t+bound,ready-(t+bound)));
            }
        }
        releases.complete(&system.jobs)?;
        let report=miss.ok_or("This trace does not demonstrate a deadline miss from setup alone. No guarantee follows.")?;
        Ok(Witness {
            system,
            trace: text.to_owned(),
            report,
        })
    }
}
