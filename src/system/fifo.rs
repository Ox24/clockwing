//! Nonpreemptive FIFO with sporadic inputs. A flow has at most one
//! outstanding job, including the job running on the processor.
use super::{number, Check, Job, Manifest, System};
use std::fmt::Write;

impl Manifest {
    /// An events manifest starts on line one with the worst-case elapsed
    /// dispatch overhead, followed by the same target data as a system.
    pub fn events(raw: String) -> Check<Self> {
        if raw.len() > 16384 {
            return Err("system manifest exceeds 16384 bytes".into());
        }
        let (first, body) = raw.split_once('\n').ok_or("missing FIFO header")?;
        let header = first
            .split('#')
            .next()
            .unwrap()
            .split_ascii_whitespace()
            .collect::<Vec<_>>();
        let ["fifo", ns] = header.as_slice() else {
            return Err("expected fifo SETUP on the first line (nanoseconds per job)".into());
        };
        let setup = number(ns)?;
        let mut manifest = Self::parse(body.into())?;
        manifest.raw = raw;
        manifest.setup = Some(setup);
        Ok(manifest)
    }
    pub fn setup(&self) -> Option<u32> {
        self.setup
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Run {
    pub setup: u64,
    pub service: u64,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Arrival {
    pub release: u64,
    pub handler: usize,
    /// Omit to take both elapsed times at their respective bounds.
    pub actual: Option<Run>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Dispatch {
    pub pending: usize,
    pub start: u64,
    pub finish: u64,
    pub response: u64,
    pub margin: u64,
}

#[derive(Debug)]
pub struct Fifo<'a> {
    jobs: &'a [Job],
    setup: u64,
    burst: u64,
    last: [Option<u64>; 8],
    done: [u64; 8],
    release: u64,
    finish: u64,
}

impl Fifo<'_> {
    pub fn burst(&self) -> u64 {
        self.burst
    }
    /// Run one arrival. Trace errors leave the model unchanged. This
    /// computes a schedule only, without executing arbitrary input code.
    pub fn push(&mut self, arrival: Arrival) -> Check<Dispatch> {
        let Arrival {
            release,
            handler: i,
            actual,
        } = arrival;
        let job = self.jobs.get(i).ok_or("unknown handler index")?;
        let a = &job.limits;
        let run = actual.unwrap_or(Run {
            setup: self.setup,
            service: a.service_ns,
        });
        if run.setup > self.setup || run.service > a.service_ns {
            return Err(format!(
                "handler {i} exceeds setup {} ns or elapsed service {} ns",
                self.setup, a.service_ns
            ));
        }
        if release < self.release {
            return Err("arrivals must be in nondecreasing order".into());
        }
        if let Some(t) = self.last[i] {
            if release - t < a.slot.period {
                return Err(format!(
                    "handler {i} arrived {} ns too early for its {} ns minimum gap",
                    a.slot.period - (release - t),
                    a.slot.period
                ));
            }
        }
        let pending = self.done.iter().filter(|&&t| t > release).count() + 1;
        let start = release
            .max(self.finish)
            .checked_add(run.setup)
            .ok_or("dispatch time overflow")?;
        let finish = start
            .checked_add(run.service)
            .ok_or("handoff time overflow")?;
        let response = finish - release;
        if pending > self.jobs.len()
            || self.done[i] > release
            || start - release > a.wake_ns
            || response > self.burst
            || response > a.deadline_ns
        {
            return Err("trace violates the admission invariant".into());
        }
        self.done[i] = finish;
        self.last[i] = Some(release);
        self.release = release;
        self.finish = finish;
        Ok(Dispatch {
            pending,
            start,
            finish,
            response,
            margin: a.deadline_ns - response,
        })
    }
}

impl System {
    // At most eight jobs, each charged at most one u32 duration in
    // microseconds plus one u32 setup in nanoseconds.
    fn burst(&self, setup: u64) -> u64 {
        self.jobs.iter().map(|j| setup + j.limits.service_ns).sum()
    }
    pub fn fifo(&self) -> Check<Fifo<'_>> {
        let setup = u64::from(self.manifest.setup.ok_or("expected an events manifest")?);
        if self.jobs.is_empty()
            || self.jobs.len() > 8
            || self.jobs.len() != self.manifest.tasks.len()
        {
            return Err("expected 1 to 8 FIFO handlers".into());
        }
        let burst = self.burst(setup);
        for (i, j) in self.jobs.iter().enumerate() {
            let a = &j.limits;
            for (bound, limit, required) in [
                ("deadline", a.deadline_ns, burst),
                ("minimum gap", a.slot.period, burst),
                ("start jitter", a.wake_ns, burst - a.service_ns),
            ] {
                if required > limit {
                    return Err(format!(
                        "handler {i} ({}): FIFO needs {required} ns for {bound}, limit {limit} ns (deficit {} ns). Simultaneous arrivals with this handler last.",
                        j.program.name, required-limit));
                }
            }
        }
        Ok(Fifo {
            jobs: &self.jobs,
            setup,
            burst,
            last: [None; 8],
            done: [0; 8],
            release: 0,
            finish: 0,
        })
    }

    pub(super) fn events_report(&self, setup: u64) -> String {
        let mut out = String::new();
        let m = self.manifest.target;
        let burst = self.burst(setup);
        let n = self.jobs.len();
        writeln!(
            out,
            "Conditional FIFO guarantee · {n} sporadic handlers on one processor"
        )
        .unwrap();
        writeln!(out,"Setup ≤ {setup} ns per arrival · unavailable ≤ {} in every {} ns · opcode {} ns · entry {} ns · exit {} ns",m.cpu.loss,m.cpu.width,m.opcode,m.entry,m.exit).unwrap();
        writeln!(
            out,
            "{} / {} bytes of guest linear memory · host, queue, stack and engine are separate",
            n * 65536,
            m.memory
        )
        .unwrap();
        writeln!(out,"Capacity {n} jobs including the running job · response ≤ {burst} ns for every legal arrival sequence").unwrap();
        for (i, job) in self.jobs.iter().enumerate() {
            let a = &job.limits;
            let wait = burst - a.service_ns;
            writeln!(
                out,
                "\nHandler {i} · {} · task-{i}.wasm ({} bytes)",
                job.program.name,
                job.guest.len()
            )
            .unwrap();
            writeln!(
                out,
                "Minimum gap {} ns · relative deadline {} ns",
                a.slot.period, a.deadline_ns
            )
            .unwrap();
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
                "Start ≤ {wait} / {} ns · service ≤ {} ns · deadline margin {} ns",
                a.wake_ns,
                a.service_ns,
                a.deadline_ns - burst
            )
            .unwrap();
        }
        out.push_str("\nAssumes FIFO order, bounded setup without extra idle time, stated gaps, processor service and operation prices. Up to 128 byte accesses in each direction per job. Handoff is the endpoint. Use --verify or --check for machine checking.\n");
        out
    }

    pub fn simulate(&self, text: &str) -> Check<String> {
        let mut fifo = self.fifo()?;
        let mut result =
            String::from("release_ns handler pending start_ns finish_ns response_ns margin_ns\n");
        let mut count = 0;
        for (n, line) in text.lines().enumerate() {
            let mut fields = line.split('#').next().unwrap().split_ascii_whitespace();
            let Some(release) = fields.next() else {
                continue;
            };
            let error = || {
                format!(
                    "line {}: expected RELEASE HANDLER [SETUP SERVICE] in nanoseconds",
                    n + 1
                )
            };
            let parse = |x: &str| x.parse::<u64>().map_err(|_| error());
            let release = parse(release)?;
            let handler = fields
                .next()
                .ok_or_else(error)?
                .parse::<usize>()
                .map_err(|_| error())?;
            let actual = if let Some(x) = fields.next() {
                let setup = parse(x)?;
                let service = parse(fields.next().ok_or_else(error)?)?;
                if fields.next().is_some() {
                    return Err(error());
                }
                Some(Run { setup, service })
            } else {
                None
            };
            let d = fifo
                .push(Arrival {
                    release,
                    handler,
                    actual,
                })
                .map_err(|why| format!("line {}: {why}", n + 1))?;
            writeln!(
                result,
                "{release} {handler} {} {} {} {} {}",
                d.pending, d.start, d.finish, d.response, d.margin
            )
            .unwrap();
            count += 1;
        }
        if count == 0 {
            return Err("empty event trace".into());
        }
        Ok(result)
    }
}
