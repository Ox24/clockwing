//! One application-owned, stable process image. This code never contacts a driver.
//! The caller owns sampling, clock synchronization, exclusive publication, and
//! a watchdog that can inhibit the device independently of this process.
use super::{
    io::{self, Field},
    process::{Destination, MapFault, OutputPlan, Span},
    Fault, Machine, Op, Task,
};

/// Absolute job numbers, relative to a time origin the supervisor controls.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Id {
    pub session: u32,
    pub job: u64,
}

/// Driver observations from a completed input exchange. The station count
/// cannot stand in for individual checks of the expected devices.
#[derive(Clone, Copy, Debug, Default)]
pub struct Health {
    pub link_up: bool,
    pub complete: bool,
    pub working_counter: u32,
    pub stations: u32,
    pub all_operational: bool,
    pub synchronized: bool,
    pub coherent: bool,
}

/// An application label for each remote source in profile order. Nominal
/// sample times are relative to the origin used for the job counter.
#[derive(Clone, Copy, Debug)]
pub struct Source {
    pub id: Id,
    pub nominal_ns: u64,
    pub healthy: bool,
}

/// Data and metadata must remain one coherent snapshot through offer().
pub struct Snapshot<'a> {
    pub id: Id,
    pub read_ns: u64,
    pub health: Health,
    pub sources: &'a [Source],
    pub domain: &'a [u8],
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Reject {
    Link,
    Stations,
    Operational,
    Incomplete,
    WorkingCounter,
    Synchronization,
    Generation,
    SourceCount,
    SourceHealth(u8),
    SourceGeneration(u8),
    SourceTime(u8),
    Resolution(u8),
    Response(u8),
}

/// A stop yields no permission to transmit any bytes, even fallback.
/// A separate supervisor must handle this state and re-establish the epoch.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Stop {
    Locked,
    MissingReceipt,
    UnexpectedReceipt,
    WrongReceipt,
    LateReceipt,
    BadTime,
    Wake,
    Work,
    Image,
    Incoherent,
    Exhausted,
    Restart,
}

#[derive(Clone, Copy, Debug)]
#[must_use]
pub struct Offer {
    pub id: Id,
    pub fault: Fault,
    pub rejected: Option<Reject>,
    pub input_age_us: Option<u32>,
    pub gate_ns: u64,
    pub until_ns: u64,
}

/// Observe the actual input and result of a compiled delay. These are
/// register indices, not addresses taken from the process image.
#[derive(Clone, Copy, Debug)]
pub struct Delay {
    pub source: u8,
    pub result: u8,
    pub duration_us: u32,
    pub within_us: Option<u32>,
}

const MAX_DELAYS: usize = super::CLOCK_ACTIVE / 2;

/// A nanosecond observer checks clock decisions without changing the
/// program or recomputing a controller in a different time domain.
#[derive(Default)]
struct History {
    first: [u64; MAX_DELAYS],
    active: u8,
    mature: u8,
}

impl History {
    fn observe(
        &mut self,
        now: u64,
        delays: &[Delay],
        regs: &[i32; super::SLOTS],
    ) -> Result<Option<(u64, u8)>, Reject> {
        let mut expiry = None;
        for (i, d) in delays.iter().enumerate() {
            let mask = 1u8 << i;
            let high = regs[d.source as usize] != 0;
            if !high {
                self.active &= !mask;
                self.mature &= !mask;
            } else if self.active & mask == 0 {
                self.active |= mask;
                self.first[i] = now;
            }
            let ready = high
                && now
                    .checked_sub(self.first[i])
                    .is_some_and(|x| x >= u64::from(d.duration_us) * 1000);
            if ready != (regs[d.result as usize] != 0) {
                return Err(Reject::Resolution(i as u8));
            }
            if ready && self.mature & mask == 0 {
                self.mature |= mask;
                if let Some(budget) = d.within_us {
                    // A deadline beyond the representable epoch cannot be
                    // missed by any representable handoff in this session.
                    let end = self.first[i].saturating_add(u64::from(budget) * 1000);
                    if expiry.is_none_or(|(time, _)| end < time) {
                        expiry = Some((end, i as u8));
                    }
                }
            }
        }
        Ok(expiry)
    }
}

/// Only immutable compiler-checked task images and their own bindings may
/// be used. The envelope is in microseconds. The runtime clock is in ns.
#[derive(Clone, Copy)]
pub struct Config<'a> {
    pub width: usize,
    pub stations: u32,
    pub working_counter: u32,
    pub period: u32,
    pub phase: u32,
    pub jitter: u32,
    pub preparation: u32,
    pub skew: u32,
    pub epochs: &'a [i32],
    pub inputs: &'a [Field],
    pub outputs: &'a [Destination],
    /// Optional diagnostic field co-latched with the command. Reserve a
    /// separate, non-actuating bit for parity of the expected job.
    pub marker: Option<(u16, u8)>,
    pub delays: &'a [Delay],
}

pub struct Plan<'a> {
    task: &'a Task<'a>,
    layout: Config<'a>,
    writes: OutputPlan<'a>,
}

impl<'a> Plan<'a> {
    /// Setup only. Validate bit ownership in both directions. Compare the
    /// small port lists in place, without a table indexed by domain bytes.
    pub fn new(task: &'a Task<'a>, layout: Config<'a>) -> Result<Self, MapFault> {
        let c = layout;
        if c.stations == 0
            || c.working_counter == 0
            || c.epochs.len() > 32
            || c.epochs.is_empty() && c.skew != 0
            || c.phase >= c.period
            || c.preparation == 0
            || task.commit == 0
            || task.deadline > c.period
            || u64::from(c.jitter) + u64::from(c.preparation) + u64::from(task.commit)
                > u64::from(task.deadline)
        {
            return Err(MapFault::Value);
        }
        if c.delays.len() > MAX_DELAYS
            || !c.delays.is_empty() && task.clock.is_none()
            || c.delays.iter().any(|d| {
                d.duration_us == 0
                    || d.within_us == Some(0)
                    || d.source >= d.result
                    || !matches!(task.code.get(d.result as usize),
                 Some(Op::Binary(super::Bin::And,x,_)) if *x==d.source)
            })
        {
            return Err(MapFault::Value);
        }
        let writes = OutputPlan::new(task, c.width, c.outputs)?;
        let mut used = [false; 32];
        let mut fields = c.inputs.iter().enumerate();
        for op in task.code {
            if let Op::Input(port) = op {
                let (i, f) = fields.next().ok_or(MapFault::Missing)?;
                let k = usize::from(f.source);
                if k >= c.epochs.len().max(1) {
                    return Err(MapFault::Unknown);
                }
                used[k] = true;
                let span = Span::checked(*port, f.offset, f.wire, c.width)?;
                for other in &c.inputs[..i] {
                    span.separate(other.offset, other.wire)?;
                }
                for d in c.outputs {
                    span.separate(d.offset, d.wire)?;
                }
            }
        }
        if fields.next().is_some() {
            return Err(MapFault::Unknown);
        }
        if used[..c.epochs.len()].contains(&false) {
            return Err(MapFault::Missing);
        }
        if let Some((byte, bit)) = c.marker {
            let span = Span::marker(byte, bit, c.width)?;
            for d in c.outputs {
                span.separate(d.offset, d.wire)?;
            }
            for f in c.inputs {
                span.separate(f.offset, f.wire)?;
            }
        }
        Ok(Self {
            task,
            layout,
            writes,
        })
    }

    fn validate(&self, id: Id, read: &Snapshot<'_>, cycle_ns: u64) -> Result<u32, Reject> {
        let c = self.layout;
        let h = read.health;
        if !h.link_up {
            return Err(Reject::Link);
        }
        if h.stations != c.stations {
            return Err(Reject::Stations);
        }
        if !h.all_operational {
            return Err(Reject::Operational);
        }
        if !h.complete {
            return Err(Reject::Incomplete);
        }
        if h.working_counter != c.working_counter {
            return Err(Reject::WorkingCounter);
        }
        if !h.synchronized {
            return Err(Reject::Synchronization);
        }
        if read.id != id {
            return Err(Reject::Generation);
        }
        if read.sources.len() != c.epochs.len() {
            return Err(Reject::SourceCount);
        }
        let mut oldest = 0;
        for (i, (tag, offset)) in read.sources.iter().zip(c.epochs).enumerate() {
            let k = i as u8;
            if !tag.healthy {
                return Err(Reject::SourceHealth(k));
            }
            if tag.id != id {
                return Err(Reject::SourceGeneration(k));
            }
            let sample = i128::from(cycle_ns) + i128::from(*offset) * 1000;
            if sample != i128::from(tag.nominal_ns) {
                return Err(Reject::SourceTime(k));
            }
            let upper = i128::from(read.read_ns) + i128::from(c.skew) * 1000 - sample;
            let age = u64::try_from(upper)
                .ok()
                .and_then(ceil_us)
                .ok_or(Reject::SourceTime(k))?;
            oldest = oldest.max(age);
        }
        Ok(oldest)
    }

    // Keep cold setup temporaries out of the scan owner's stack frame.
    #[inline(never)]
    pub fn start(self, first: Id) -> Controller<'a> {
        Controller {
            vm: Machine::new(self.task),
            history: History::default(),
            plan: self,
            id: first,
            state: State::Ready,
        }
    }
}

fn ceil_us(ns: u64) -> Option<u32> {
    u32::try_from(ns.div_ceil(1000)).ok()
}

#[derive(Clone, Copy)]
enum State {
    Ready,
    Waiting { gate: u64, until: u64 },
    Locked,
}

pub struct Controller<'a> {
    plan: Plan<'a>,
    vm: Machine,
    history: History,
    id: Id,
    state: State,
}

impl Controller<'_> {
    /// A new session requires external supervision, flushed old traffic
    /// and a strictly later job. No old application state is retained.
    pub fn rearm(&mut self, first: Id) -> Result<(), Stop> {
        if !matches!(self.state, State::Locked)
            || first.session <= self.id.session
            || first.job <= self.id.job
        {
            return Err(Stop::Restart);
        }
        // Reset in place. Avoid constructing a second Machine on the stack.
        self.vm.regs.fill(0);
        self.vm.state = self.plan.task.initial;
        self.vm.next = self.plan.task.initial;
        self.vm.image = self.plan.task.fallback;
        self.history = History::default();
        self.id = first;
        self.state = State::Ready;
        Ok(())
    }

    /// The caller can report a failed send or an independent trip.
    pub fn stop(&mut self) {
        self.state = State::Locked;
    }

    pub fn expected(&self) -> Option<Id> {
        matches!(self.state, State::Ready).then_some(self.id)
    }

    /// Call once after acquiring the snapshot. The closure must sample the
    /// same monotonic clock immediately after the guest prepares its scan.
    /// On error no bytes have been staged and no transfer is permitted.
    pub fn offer(
        &mut self,
        read: Snapshot<'_>,
        shadow: &mut [u8],
        clock: impl FnOnce() -> u64,
    ) -> Result<Offer, Stop> {
        let prior = core::mem::replace(&mut self.state, State::Locked);
        match prior {
            State::Locked => return Err(Stop::Locked),
            State::Waiting { .. } => return Err(Stop::MissingReceipt),
            State::Ready => {}
        }
        let plan = &self.plan;
        let c = plan.layout;
        if read.domain.len() != c.width || shadow.len() != c.width {
            return Err(Stop::Image);
        }
        if !read.health.coherent {
            return Err(Stop::Incoherent);
        }
        let id = self.id;
        let cycle_ns = id
            .job
            .checked_mul(u64::from(c.period) * 1000)
            .ok_or(Stop::Exhausted)?;
        let release_ns = cycle_ns
            .checked_add(u64::from(c.phase) * 1000)
            .ok_or(Stop::Exhausted)?;
        let delay = read.read_ns.checked_sub(release_ns).ok_or(Stop::BadTime)?;
        let start = ceil_us(delay)
            .filter(|x| *x <= c.jitter)
            .ok_or(Stop::Wake)?;
        let age = plan.validate(id, &read, cycle_ns);
        let stamp = super::Stamp {
            expected: id.job as u32,
            sequence: id.job as u32,
            start,
            age: age.unwrap_or(0),
            invalid: age.is_err(),
        };
        let (input, stamp) = io::gather(plan.task, stamp, c.inputs, |_| Some(read.domain));
        let mut pending = self.vm.prepare(plan.task, &input, stamp);
        let mut rejected = age.err();
        let expiry = if pending.fault == Fault::Ok {
            match self
                .history
                .observe(read.read_ns, c.delays, &pending.machine.regs)
            {
                Ok(limit) => limit,
                Err(why) => {
                    rejected = Some(why);
                    pending.fault = Fault::Clock;
                    None
                }
            }
        } else {
            None
        };
        let gate = clock();
        let delta = gate.checked_sub(read.read_ns).ok_or(Stop::BadTime)?;
        let work = ceil_us(delta)
            .filter(|x| *x <= c.preparation)
            .ok_or(Stop::Work)?;
        let until = gate
            .checked_add(u64::from(plan.task.commit) * 1000)
            .ok_or(Stop::Exhausted)?;
        if let Some((_, index)) = expiry.filter(|(deadline, _)| until > *deadline) {
            rejected = Some(Reject::Response(index));
            pending.fault = Fault::Late;
        }
        let result = pending.finish(start.checked_add(work).ok_or(Stop::Exhausted)?);
        if result.fault != Fault::Ok {
            self.history = History::default();
        }
        plan.writes
            .stage(result.output, read.domain, shadow)
            .map_err(|_| Stop::Image)?;
        if let Some((byte, bit)) = c.marker {
            let p = &mut shadow[usize::from(byte)];
            *p = (*p & !(1 << bit)) | (((id.job & 1) as u8) << bit);
        }
        self.state = State::Waiting { gate, until };
        Ok(Offer {
            id,
            fault: result.fault,
            rejected,
            input_age_us: age.ok(),
            gate_ns: gate,
            until_ns: until,
        })
    }

    /// Record the actual local handoff. This cannot retract an earlier write
    /// or attest to any field device. An error inhibits subsequent offers.
    pub fn handed(&mut self, id: Id, time_ns: u64) -> Result<(), Stop> {
        let prior = core::mem::replace(&mut self.state, State::Locked);
        let State::Waiting { gate, until } = prior else {
            return Err(Stop::UnexpectedReceipt);
        };
        if id != self.id {
            return Err(Stop::WrongReceipt);
        }
        if time_ns < gate {
            return Err(Stop::BadTime);
        }
        if time_ns > until {
            return Err(Stop::LateReceipt);
        }
        self.id.job = id.job.checked_add(1).ok_or(Stop::Exhausted)?;
        self.state = State::Ready;
        Ok(())
    }
}
