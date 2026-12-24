//! Translation certificates for a concrete controller. The quick estimates
//! here are proposals. Lean checks the numbers against the independently
//! lowered code, and checks both parsing and encoding of the supplied file.
use crate::{
    analyze,
    core::{Bin, Fault, Machine, Op, Stamp},
    Check, Profile, Program,
};
use std::fmt::Write;

pub(crate) mod origin;
mod proof;
pub use origin::{attest, expansion};
pub use proof::{certificate, quoted};

/// A conservative allocation limit on the development host. The generated
/// binary is much smaller even for the largest possible instruction list.
pub const MAX_BINARY: usize = 65536;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Bounds {
    pub targets: usize,
    pub normal: usize,
    pub begin: usize,
    /// Only after histories of the module initialized from its own data.
    pub reachable_begin: usize,
    pub cut: usize,
    pub finish: usize,
    pub paired: usize,
    pub reset: usize,
    pub commit: usize,
    pub stale: usize,
    pub structural_finish: usize,
    pub try_witness: bool,
}

/// Count fallthrough and the last possibly rejecting guard inside each
/// emitted instruction. A rejection takes five more operations than the
/// path prefix up to and including the guard itself.
fn prices(op: Op) -> (usize, Option<usize>) {
    match op {
        Op::Input(_) => (11, Some(11)),
        Op::Old(_) | Op::Not(_) => (3, None),
        Op::Clock(_) => (29, Some(21)),
        Op::Const(_) => (2, None),
        Op::Binary(b, _, _) => match b {
            Bin::Add | Bin::Sub | Bin::Mul => (17, Some(14)),
            Bin::Div => (20, Some(17)),
            Bin::Min | Bin::Max => (7, None),
            _ => (4, None),
        },
        Op::Select(..) | Op::Next(..) => (5, None),
        Op::Write(..) => (6, None),
        Op::Assert(_) | Op::Ensure(_) | Op::Require(_) => (3, Some(3)),
    }
}

impl Bounds {
    pub fn new(p: &Program, h: &Profile) -> Check<Self> {
        let task = p.bind(h)?;
        let clock = usize::from(p.clock().is_some());
        let targets = p.states.len() + p.outputs.len() + 2 * clock;
        let (mut prefix, mut longest) = (23, 28);
        // Keep the entire prefix through the last domain condition.
        // On fallthrough, the contract rules out any later failure.
        let (mut cut, mut prefix_cost) = (0, 28);
        for (index, &op) in p.code.iter().enumerate() {
            let (live, guard) = prices(op);
            if let Some(at) = guard {
                longest = longest.max(prefix + at + 5);
            }
            prefix += live;
            if matches!(
                op,
                Op::Clock(_) | Op::Input(_) | Op::Old(_) | Op::Require(_)
            ) {
                cut = index + 1;
                prefix_cost = longest.max(prefix + 1);
            }
        }
        let normal = prefix + 1;
        let begin = normal.max(longest);
        let reachable_begin = normal.max(prefix_cost);
        let reset = 17 + 3 * targets;
        let commit = 43 + 8 * clock + 4 * targets;
        let stale = 46 + 8 * clock + 3 * targets;
        let finish = commit.max(stale);
        let paired = (normal + finish).max(begin + reset);
        let structural_finish = 46 + 8 * clock + 4 * targets;

        // A sufficient witness search. An unsuccessful search leaves the
        // upper proof intact. The proof checks the witness by reduction.
        let mut machine = Machine::new(&task);
        let trial = |machine: &mut Machine, id, age| {
            let stamp = Stamp {
                expected: id,
                sequence: id,
                invalid: false,
                age,
                start: 0,
            };
            machine.prepare(&task, &[0; 128], stamp).finish(1).fault
        };
        let primed = trial(&mut machine, 0, 0) == Fault::Ok;
        let (age, status) = if stale > commit {
            (p.fresh, Fault::Stale)
        } else {
            (0, Fault::Ok)
        };
        let try_witness =
            primed && trial(&mut machine, 1, age) == status && normal + finish == paired;
        Ok(Self {
            targets,
            normal,
            begin,
            reachable_begin,
            cut,
            finish,
            paired,
            reset,
            commit,
            stale,
            structural_finish,
            try_witness,
        })
    }

    pub fn summary(&self, checked: bool) -> String {
        let label = match (self.try_witness, checked) {
            (true, true) => "exact maximum",
            (true, false) => "upper bound with a proposed witness",
            _ => "upper bound",
        };
        format!(
            "Direct Wasm from initialization · begin ≤ {} · matching finish ≤ {}\nPair {label} {} opcodes · independent structural sum {}\nNo elapsed-time guarantee. Include all host work and clock uncertainty.",
            self.reachable_begin,self.finish,self.paired,self.begin+self.structural_finish
        )
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Offer {
    pub puts: u32,
    pub gets: u32,
    pub before: u64,
    pub after: u64,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Quote {
    pub front: u64,
    pub back: u64,
    pub all: u64,
    pub front_ns: u64,
    pub back_ns: u64,
    pub ceiling: u64,
}

impl Quote {
    pub fn summary(&self) -> String {
        format!(
            "Before gate   {} opcodes in {} ns\nAfter gate    {} opcodes in {} ns\nFull transfer ≤ {} opcodes\nLargest whole-ns price fitting both tests · {} ns/opcode\n",
            self.front, self.front_ns, self.back, self.back_ns, self.all, self.ceiling
        )
    }
}

impl Offer {
    /// Allow a zero ceiling. It tells a user that no positive integer
    /// nanosecond price fits. A negative budget is a separate error.
    pub fn quote(self, p: &Program, h: &Profile) -> Check<Quote> {
        let b = Bounds::new(p, h)?;
        let front = 12 * u64::from(self.puts) + b.reachable_begin as u64;
        let back = 6 * u64::from(self.gets) + b.finish as u64;
        let all = 12 * u64::from(self.puts) + b.paired as u64 + 6 * u64::from(self.gets);
        let work = analyze(p, h).cost as u64 * 1000;
        let tail = u64::from(h.commit) * 1000;
        let front_ns = (work - tail)
            .checked_sub(self.before)
            .ok_or("before-gate overhead exceeds the entire preparation budget")?;
        let back_ns = tail
            .checked_sub(self.after)
            .ok_or("after-gate overhead exceeds the entire publication budget")?;
        let ceiling = (front_ns / front).min(back_ns / back);
        Ok(Quote {
            front,
            back,
            all,
            front_ns,
            back_ns,
            ceiling,
        })
    }
}

pub fn offer(words: &[&str]) -> Check<Offer> {
    if !(4..=5).contains(&words.len())
        || words
            .iter()
            .any(|w| w.is_empty() || !w.bytes().all(|c| c.is_ascii_digit()))
    {
        return Err("give byte puts, byte gets, other work before and after the gate in ns, and optionally ns per opcode".into());
    }
    Ok(Offer {
        puts: words[0].parse().map_err(|_| "invalid put count")?,
        gets: words[1].parse().map_err(|_| "invalid get count")?,
        before: words[2]
            .parse()
            .map_err(|_| "invalid preparation overhead")?,
        after: words[3]
            .parse()
            .map_err(|_| "invalid publication overhead")?,
    })
}

pub fn price(p: &Program, h: &Profile, words: &[&str]) -> Check<String> {
    let offer = offer(words)?;
    let q = offer.quote(p, h)?;
    let mut text = q.summary();
    if let Some(raw) = words.get(4) {
        let cost: u64 = raw.parse().map_err(|_| "invalid opcode price")?;
        if cost == 0 {
            return Err("use a positive price in nanoseconds".into());
        }
        let a = i128::from(q.front_ns) - i128::from(cost) * i128::from(q.front);
        let b = i128::from(q.back_ns) - i128::from(cost) * i128::from(q.back);
        let bound = u128::from(offer.before)
            + u128::from(offer.after)
            + u128::from(cost) * u128::from(q.all);
        writeln!(text,"At {cost} ns/opcode · preparation slack {a} ns · publication slack {b} ns\nCombined upper bound {bound} ns before adding wake-up delay").unwrap();
        if cost > q.ceiling {
            return Err(format!("{text}At least one budget is exceeded."));
        }
    }
    text.push_str(
        "Conditional on the IR proof, opcode price and both overhead bounds. Use --verify for a checked quote.",
    );
    Ok(text)
}
