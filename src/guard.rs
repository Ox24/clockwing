//! A clocked publisher outside the controller. Pure development model and
//! Verilog generator. A software call cannot substitute for an independent clock.
use crate::{analyze, core::Image, Check, Profile, Program};
use std::fmt::Write;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[repr(u8)]
pub enum Cause {
    Ok = 0,
    #[default]
    Reset = 1,
    Health = 2,
    Arm = 3,
    Sample = 4,
    Stale = 5,
    Exhausted = 6,
    Window = 7,
    Duplicate = 8,
    Ticket = 9,
    Rejected = 10,
    Image = 11,
    Missing = 12,
}

#[derive(Clone, Copy, Debug)]
pub struct Offer {
    pub session: u32,
    pub job: u32,
    pub status: u8,
    pub image: Image,
}

/// All signals are synchronous in this model. A trusted snapshot owner
/// supplies the current generation's upper age bound on a release edge.
#[derive(Clone, Copy, Debug)]
pub struct Signals {
    pub health: bool,
    pub arm: Option<u32>,
    pub sample_age: Option<u32>,
    pub offer: Option<Offer>,
}

impl Signals {
    pub fn quiet() -> Self {
        Self {
            health: true,
            arm: None,
            sample_age: None,
            offer: None,
        }
    }
}

#[derive(Debug)]
pub struct Guard<'a> {
    task: &'a Program,
    padding: Image,
    phase: u32,
    cutoff: u32,
    due: u32,
}

#[derive(Clone, Debug)]
pub struct State {
    /// Offset of the edge about to be consumed.
    pub tick: u32,
    pub session: u32,
    pub job: u32,
    pub cause: Cause,
    pub holding: Option<Image>,
    pub visible: Image,
    pub released: bool,
    pub published: bool,
}

/// Generate the task timing proof and specialize the independent guard rules.
/// A bound per operation still has to cover the real transfer to the guard.
pub fn lean(task: &Program, host: &Profile) -> Check<String> {
    let g = Guard::new(task, host)?;
    let mut out = crate::lean(task, host)?;
    out.push_str(&include_str!("../proofs/Guard.lean").replacen("import Std", "", 1));
    let (p, a, d, f, n) = (
        task.period,
        host.phase,
        task.deadline,
        task.fresh,
        task.code.len(),
    );
    let (j, b, k, c) = (host.jitter, host.fixed, host.step, host.commit);
    let (first, cut, due, max_age) = (g.boot().tick, g.cutoff, g.due, g.max_age());
    let (min_gap, max_gap) = g.silence_interval();
    let max_held = g.last_held_age();
    writeln!(
        out,
        r#"
namespace GuardInstance
open ClockwingGuard

theorem schedule :
    {cut} = {j} + {b} + Instance.program.length * {k} ∧
    {due} = {cut} + {c} ∧ {max_age} + {due} = {f} := by
  rw [Instance.shape.2]
  decide

theorem fits (xs : List Nat) (len : xs.length ≤ Instance.program.length)
    (prices : ∀ a ∈ xs, a ≤ {k}) :
    {j} + {b} + xs.sum ≤ {cut} := by
  have bound := Clockwing.response xs {n} {k} {j} {b} 0 {cut}
    (by rw [Instance.shape.2] at len; exact len) prices (by decide)
  omega

theorem handoff {{α : Type}} (age job : Nat) (es : List (Event α))
    (snapshot : age ≤ {max_age}) (n : es.length = {due}) :
    elapsed {p} {first} ({a}+{p}*job+es.length) = {due} ∧
    es.length ≤ {d} ∧ age+es.length ≤ {f} ∧
    (∀ v, decideAt {cut} es = some v ↔
      ∃ i j : Nat, 1+i ≤ {cut} ∧ i+1+j = {due} ∧ es = silent i ++ .send v :: silent j) :=
  contract {p} {a} {first} {cut} {due} {d} {f} age job es
     (by decide) (by decide) (by decide) (by decide) snapshot n

theorem absent {{α : Type}} :
    decideAt (α:=α) {cut} (silent {due}) = none := stalled _ _

theorem final_offer {{α : Type}} (v : α) (t : Nat) (ok : 1 ≤ t ∧ t ≤ {cut}) :
    let xs := silent (t-1) ++ Event.send v :: silent ({due}-t)
    xs.length = {due} ∧ decideAt {cut} xs = some v ∧
    decideAt (α:=α) {cut} (silent {due}) = none ∧
    {min_gap} ≤ {p}+{due}-t ∧ {p}+{due}-t ≤ {max_gap} :=
  after_send {p} {cut} {due} {c} t v ok (by decide)

theorem gaps (d : Nat) :
    (∃ i : Nat, 1 ≤ i ∧ i ≤ {cut} ∧ {p}+{due}-i = d) ↔
      {min_gap} ≤ d ∧ d ≤ {max_gap} :=
  gap_iff {p} {cut} {due} {c} d (by decide)

theorem held (age t : Nat) (snapshot : age ≤ {max_age})
    (during : {due} ≤ t ∧ t < {p}+{due}) :
    age+t ≤ {max_held} ∧
    (age+t = {max_held} ↔ age+{due} = {f} ∧ t+1 = {p}+{due}) :=
  held_age age {due} {f} {p} t (by decide) (by omega) during

theorem policy (gapCap ageCap : Nat) :
    ((∀ i : Nat, 1 ≤ i ∧ i ≤ {cut} → {p}+{due}-i ≤ gapCap) ∧
     (∀ age t : Nat, age+{due} ≤ {f} → {due} ≤ t ∧ t < {p}+{due} → age+t ≤ ageCap)) ↔
      {max_gap} ≤ gapCap ∧ {max_held} ≤ ageCap :=
  limits {p} {cut} {due} {f} gapCap ageCap (by decide)

#print axioms schedule
#print axioms fits
#print axioms handoff
#print axioms absent
#print axioms final_offer
#print axioms gaps
#print axioms held
#print axioms policy
end GuardInstance"#
    )
    .unwrap();
    Ok(out)
}

impl<'a> Guard<'a> {
    pub fn new(task: &'a Program, host: &Profile) -> Check<Self> {
        task.require_periodic()?;
        let report = analyze(task, host);
        report.require()?;
        let due = u32::try_from(report.response).map_err(|_| "invalid guard response")?;
        if due >= task.period {
            return Err("guard needs a publication edge strictly before the next release".into());
        }
        if due > task.fresh {
            return Err(
                "guard snapshots at nominal release and must fit freshness including jitter".into(),
            );
        }
        let mut padding = [255; 128];
        for (_, p) in &task.outputs {
            let at = usize::from(p.at);
            padding[at..at + if p.bit { 1 } else { 4 }].fill(0);
        }
        Ok(Self {
            task,
            padding,
            phase: host.phase,
            cutoff: due - host.commit,
            due,
        })
    }

    pub fn due(&self) -> u32 {
        self.due
    }
    pub fn cutoff(&self) -> u32 {
        self.cutoff
    }
    pub fn max_age(&self) -> u32 {
        self.task.fresh - self.due
    }

    pub fn boot(&self) -> State {
        State {
            tick: (self.task.period - self.phase) % self.task.period,
            session: 0,
            job: 0,
            cause: Cause::Reset,
            holding: None,
            visible: self.task.fallback,
            released: false,
            published: false,
        }
    }

    fn valid(&self, image: &Image) -> bool {
        image
            .iter()
            .zip(&self.padding)
            .all(|(&x, &mask)| x & mask == 0)
            && self
                .task
                .outputs
                .iter()
                .all(|(_, p)| (p.low..=p.high).contains(&p.read(image)))
    }

    /// The order also defines fault precedence when several conditions fail.
    fn check(&self, s: &State, e: Signals) -> Cause {
        if !e.health {
            return Cause::Health;
        }
        if let Some(session) = e.arm {
            if s.cause == Cause::Ok || s.tick != 0 || session <= s.session || e.offer.is_some() {
                return Cause::Arm;
            }
        } else if s.cause != Cause::Ok {
            return s.cause;
        }
        if s.tick == 0 {
            if e.arm.is_none() && s.job == u32::MAX {
                return Cause::Exhausted;
            }
            match e.sample_age {
                None => return Cause::Sample,
                Some(t) if t > self.max_age() => return Cause::Stale,
                _ => (),
            }
        }
        if let Some(pkt) = e.offer {
            if s.tick == 0 || s.tick > self.cutoff {
                return Cause::Window;
            }
            if s.holding.is_some() {
                return Cause::Duplicate;
            }
            if (pkt.session, pkt.job) != (s.session, s.job) {
                return Cause::Ticket;
            }
            if pkt.status != 0 {
                return Cause::Rejected;
            }
            if !self.valid(&pkt.image) {
                return Cause::Image;
            }
        }
        if s.tick == self.due && s.holding.is_none() {
            return Cause::Missing;
        }
        Cause::Ok
    }

    /// Advance exactly one independent tick. A failure immediately clears
    /// any saved candidate. Only a strictly newer supervised arm can recover.
    pub fn step(&self, s: &mut State, e: Signals) {
        let cause = self.check(s, e);
        let release = s.tick == 0 && cause == Cause::Ok;
        let publish = s.tick == self.due && cause == Cause::Ok;
        s.released = release;
        s.published = publish;
        s.cause = cause;
        if cause != Cause::Ok {
            s.holding = None;
            s.visible = self.task.fallback;
        } else if release {
            s.holding = None;
            if let Some(session) = e.arm {
                s.session = session;
                s.job = 0;
                s.visible = self.task.fallback;
            } else {
                s.job += 1;
            }
        } else if publish {
            s.visible = s.holding.take().expect("only a saved result can publish");
        } else if let Some(pkt) = e.offer {
            s.holding = Some(pkt.image);
        }
        s.tick = if s.tick == self.task.period - 1 {
            0
        } else {
            s.tick.wrapping_add(1)
        };
    }

    /// Delay from the last accepted offer through the next silent handoff.
    /// Both releases must be valid and no earlier fault may intervene.
    pub fn silence_interval(&self) -> (u64, u64) {
        let next = u64::from(self.task.period) + u64::from(self.due);
        (next - u64::from(self.cutoff), next - 1)
    }

    /// Age of the current snapshot at the last discrete edge before replacement,
    /// evaluated at the largest age admitted on release.
    pub fn last_held_age(&self) -> u64 {
        u64::from(self.task.fresh) + u64::from(self.task.period) - 1
    }

    pub fn limits_from(&self, gap: &str, age: &str) -> Check<String> {
        self.limits(
            gap.parse()
                .map_err(|_| "Expected unsigned maximum offer gap in us.")?,
            age.parse()
                .map_err(|_| "Expected unsigned maximum held age in us.")?,
        )
    }

    /// Evaluate the exact universal conditions in GuardInstance.policy.
    /// These limits are additional requirements, never runtime timers.
    pub fn limits(&self, gap: u64, age: u64) -> Check<String> {
        let (_, worst) = self.silence_interval();
        let oldest = self.last_held_age();
        let mut errors = Vec::new();
        if worst > gap {
            errors.push(format!(
                "Gap limit {gap} us exceeded. A final offer at tick 1 followed by silence reaches fallback at tick {}, a gap of {worst} us.",
                worst+1
            ));
        }
        if oldest > age {
            errors.push(format!(
                "Held age limit {age} us exceeded. A snapshot aged {} us at release reaches {oldest} us at tick {worst}, just before replacement.",
                self.max_age()
            ));
        }
        if errors.is_empty() {
            Ok(format!("Both limits fit the two-release model. Maximum final-offer gap {worst} us (limit {gap}). Maximum current snapshot age while held {oldest} us (limit {age})."))
        } else {
            Err(errors.join("\n"))
        }
    }

    pub fn describe(&self) -> String {
        let (lo, hi) = self.silence_interval();
        format!("{} · independent output guard\nPhase {} us · period {} us · deadline {} us\nAccept exactly one offer at ticks 1–{} · publish at tick {}\nMaximum age at release {} us · freshness at publication {} us\nFrom last offer to fallback if the next job is silent and otherwise healthy {lo}–{hi} us\nCurrent snapshot age at final held tick at most {} us\nA missed result selects fallback and disarms. Offline model only.",
            self.task.name,self.phase,self.task.period,self.task.deadline,self.cutoff,self.due,self.max_age(),self.task.fresh,self.last_held_age())
    }

    /// Only decimal or fixed-width hexadecimal constants enter the template.
    pub fn rtl(&self) -> String {
        fn hex(img: &Image) -> String {
            img.iter().rev().map(|b| format!("{b:02x}")).collect()
        }
        let mut tests = String::new();
        for (_, p) in &self.task.outputs {
            let lo = u32::from(p.at) * 8;
            if p.bit {
                writeln!(tests, "    && (offer_data[{}:{}] <= 8'd1)", lo + 7, lo).unwrap();
            } else {
                for (cmp, bound) in [(">=", p.low), ("<=", p.high)] {
                    writeln!(
                        tests,
                        "    && ($signed(offer_data[{}:{}]) {} $signed(32'h{:08x}))",
                        lo + 31,
                        lo,
                        cmp,
                        bound as u32
                    )
                    .unwrap();
                }
            }
        }
        include_str!("guard.v.in")
            .replace("@FIRST@", &self.boot().tick.to_string())
            .replace("@LAST@", &(self.task.period - 1).to_string())
            .replace("@CUTOFF@", &self.cutoff.to_string())
            .replace("@DUE@", &self.due.to_string())
            .replace("@MAXAGE@", &self.max_age().to_string())
            .replace("@FALLBACK@", &hex(&self.task.fallback))
            .replace("@PAD@", &hex(&self.padding))
            .replace("@RANGES@", tests.trim_end())
    }

    pub fn replay(&self, trace: &str) -> Check<String> {
        let mut s = self.boot();
        let mut at = 0;
        let mut rows = 0;
        let mut report = String::from("time tick session job cause release saved publish");
        for (name, _) in &self.task.outputs {
            write!(report, " {name}").unwrap();
        }
        report.push('\n');
        for (i, line) in trace.lines().enumerate() {
            let v: Vec<_> = line.split('#').next().unwrap().split_whitespace().collect();
            if v.is_empty() {
                continue;
            }
            let err = || {
                format!(
                    "guard trace line {} — expected time and arm, sample, submit, trip or observe",
                    i + 1
                )
            };
            let parse = |t: &str| t.parse::<u32>().map_err(|_| err());
            let end = parse(v[0])?;
            if end < at || end >= 1_000_000 {
                return Err(format!(
                    "line {} — guard times must increase strictly in 0..999999",
                    i + 1
                ));
            }
            let mut action = Signals::quiet();
            match &v[1..] {
                ["arm", session, age] => {
                    action.arm = Some(parse(session)?);
                    action.sample_age = Some(parse(age)?);
                }
                ["sample", age] => action.sample_age = Some(parse(age)?),
                ["submit", session, job, status, values @ ..]
                    if values.len() == self.task.outputs.len() =>
                {
                    let mut image = [0; 128];
                    for (token, (_, p)) in values.iter().zip(&self.task.outputs) {
                        let n = token.parse::<i32>().map_err(|_| err())?;
                        if p.bit && !(0..=255).contains(&n) {
                            return Err(err());
                        }
                        p.write(&mut image, n);
                    }
                    action.offer = Some(Offer {
                        session: parse(session)?,
                        job: parse(job)?,
                        status: status.parse().map_err(|_| err())?,
                        image,
                    });
                }
                ["trip"] => action.health = false,
                ["observe"] => (),
                _ => return Err(err()),
            }
            if (action.sample_age.is_some() && action.arm.is_none())
                && u64::from(end) % u64::from(self.task.period) != u64::from(self.phase)
            {
                return Err(format!(
                    "line {} — sample must occur on a nominal release",
                    i + 1
                ));
            }
            while at <= end {
                let t = s.tick;
                let old = s.cause;
                self.step(&mut s, if end == at { action } else { Signals::quiet() });
                if end == at || s.released || s.published || s.cause != old {
                    rows += 1;
                    if rows > 16_384 || report.len() > 2_000_000 {
                        return Err("guard replay too large".into());
                    }
                    write!(
                        report,
                        "{at} {t} {} {} {:?} {} {} {}",
                        s.session,
                        s.job,
                        s.cause,
                        u8::from(s.released),
                        u8::from(s.holding.is_some()),
                        u8::from(s.published)
                    )
                    .unwrap();
                    for (_, p) in &self.task.outputs {
                        write!(report, " {}", p.read(&s.visible)).unwrap();
                    }
                    report.push('\n');
                }
                at += 1;
            }
        }
        if rows == 0 {
            return Err("empty guard trace".into());
        }
        Ok(report)
    }
}
