use crate::Check;

/// Relative microseconds in one cycle. The target may be in a later cycle.
/// Values from the parser are u32 or sums of at most a few such quantities.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Timing {
    pub period: i64,
    pub phase: i64,
    pub response: i64,
    pub oldest: i64,
    pub early: i64,
    pub late: i64,
    pub setup: i64,
    pub hold: i64,
    pub target: i64,
    pub uncertainty: i64,
    pub due: i64,
    pub age: i64,
}

impl Timing {
    pub fn first(&self) -> i64 {
        self.phase + self.response + self.late + self.setup
    }
    pub fn last(&self) -> i64 {
        (self.phase + self.period + self.early - self.hold - 1)
            .min(self.phase + self.due)
            .min(self.oldest + self.age)
    }
    pub fn band(&self) -> (i64, i64) {
        (
            self.first() + self.uncertainty,
            self.last() - self.uncertainty,
        )
    }
    pub fn tolerance(&self) -> i64 {
        (self.last() - self.first()).div_euclid(2)
    }
    pub fn center(&self) -> i64 {
        self.first() + self.tolerance()
    }
    pub fn ceiling(&self) -> i64 {
        self.last() - self.phase - self.late - self.setup - 2 * self.uncertainty
    }
    pub fn require(&self) -> Check<()> {
        let t = self.target;
        let u = self.uncertainty;
        let mut failures = Vec::new();
        for (name, slack) in [
            ("setup", t - u - self.first()),
            (
                "previous hold",
                self.phase + self.early + self.period - self.hold - 1 - t - u,
            ),
            ("latch deadline", self.phase + self.due - t - u),
            ("sample age", self.oldest + self.age - t - u),
        ] {
            if slack < 0 {
                failures.push(format!("{name} misses by {} us", -slack));
            }
        }
        if failures.is_empty() {
            Ok(())
        } else {
            Err(format!("REJECTED · {}", failures.join(" · ")))
        }
    }
    pub fn report(&self) -> String {
        let (lo, hi) = self.band();
        let band = if lo <= hi {
            format!("[{lo}, {hi}]")
        } else {
            "empty".into()
        };
        let limit = if self.tolerance() >= 0 {
            format!(
                "Best latch {} us · tolerates ±{} us",
                self.center(),
                self.tolerance()
            )
        } else {
            "No feasible latch at zero uncertainty".to_string()
        };
        format!("Local handoff by {} us · arrival in [{}, {}] us\nLatch {} ± {} us · allowed offsets {} us\n{}\nLatest latch response {} / {} us · oldest input {} / {} us\nResponse ceiling with movable latch {} us · current {} us\n",
            self.phase+self.response,self.phase+self.early,self.phase+self.response+self.late,
            self.target,self.uncertainty,band,limit,self.target+self.uncertainty-self.phase,self.due,
            self.target+self.uncertainty-self.oldest,self.age,self.ceiling(),self.response)
    }
}
