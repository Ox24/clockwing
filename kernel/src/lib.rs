//! Clockwing scan kernel. Only pass immutable, compiler-checked task images.
//! Loading code, I/O synchronization and time measurement belong to the host.
#![no_std]
#![forbid(unsafe_code)]
pub mod domain;
pub mod image;
pub mod io;
pub mod process;

pub const SLOTS: usize = 256;
pub const STATES: usize = 16;
// Clock-aware programs reserve the final two cells. The previous job
// number is stored as its raw u32 bits so all identifiers are usable.
pub const CLOCK_ACTIVE: usize = STATES - 2;
pub const CLOCK_JOB: usize = STATES - 1;
pub type Image = [u8; 128];
pub type State = [i32; STATES];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Port {
    pub at: u8,
    pub bit: bool,
    pub low: i32,
    pub high: i32,
}

impl Port {
    pub fn read(self, buf: &Image) -> i32 {
        let i = self.at as usize;
        if self.bit {
            buf[i].into()
        } else {
            i32::from_le_bytes([buf[i], buf[i + 1], buf[i + 2], buf[i + 3]])
        }
    }

    pub fn write(self, buf: &mut Image, n: i32) {
        let i = self.at as usize;
        if self.bit {
            buf[i] = n as u8;
        } else {
            buf[i..i + 4].copy_from_slice(&n.to_le_bytes());
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Bin {
    Add,
    Sub,
    Mul,
    Div,
    Min,
    Max,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    And,
    Or,
}

impl Bin {
    /// Evaluate one typed binary operation using the kernel's checked
    /// integer arithmetic. Boolean operands are represented by zero or one.
    pub fn apply(self, a: i32, b: i32) -> Option<i32> {
        use Bin::*;
        Some(match self {
            Add => a.checked_add(b)?,
            Sub => a.checked_sub(b)?,
            Mul => a.checked_mul(b)?,
            Div => a.checked_div(b)?,
            Min => a.min(b),
            Max => a.max(b),
            Eq => (a == b) as i32,
            Ne => (a != b) as i32,
            Lt => (a < b) as i32,
            Le => (a <= b) as i32,
            Gt => (a > b) as i32,
            Ge => (a >= b) as i32,
            And => a & b,
            Or => a | b,
        })
    }
}

/// Each instruction occupies one slot. Every operand refers to an earlier slot.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Op {
    Clock(u32),
    Input(Port),
    Old(u8),
    Const(i32),
    Not(u8),
    Binary(Bin, u8, u8),
    Select(u8, u8, u8),
    Next(u8, u8),
    Write(Port, u8),
    Assert(u8),
    Require(u8),
    Ensure(u8),
}

/// Per-profile guard for a clocked deployment. Work includes the tail.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ClockBudget {
    pub jitter: u32,
    pub work: u32,
}

pub struct Task<'a> {
    pub code: &'a [Op],
    pub initial: State,
    pub fallback: Image,
    pub deadline: u32,
    pub fresh: u32,
    pub commit: u32,
    pub clock: Option<ClockBudget>,
}

/// Age is an upper bound at the snapshot. Times are integer microseconds.
/// The supervisor supplies expected independently of the received frame.
#[derive(Debug, Clone, Copy, Default)]
pub struct Stamp {
    pub expected: u32,
    pub sequence: u32,
    pub age: u32,
    pub start: u32,
    pub invalid: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum Fault {
    Ok = 0,
    Invalid = 1,
    Sequence = 2,
    Input = 3,
    Arithmetic = 4,
    Assertion = 5,
    Clock = 6,
    Late = 7,
    Stale = 8,
    Precondition = 9,
    Postcondition = 10,
}

#[repr(C)]
pub struct Machine {
    regs: [i32; SLOTS],
    state: State,
    next: State,
    image: Image,
}

pub const WORKSPACE: usize = core::mem::size_of::<Machine>();

pub struct Pending<'a> {
    machine: &'a mut Machine,
    task: &'a Task<'a>,
    stamp: Stamp,
    fault: Fault,
}

pub struct ResultFrame<'a> {
    pub output: &'a Image,
    pub fault: Fault,
}

impl Machine {
    pub const fn new(task: &Task<'_>) -> Self {
        Self {
            regs: [0; SLOTS],
            state: task.initial,
            next: task.initial,
            image: task.fallback,
        }
    }
    pub fn state(&self) -> &State {
        &self.state
    }

    /// Restore only states from this task's own exploration. Never deserialize
    /// arbitrary external bytes here.
    #[doc(hidden)]
    pub fn from_reachable(task: &Task<'_>, state: State) -> Self {
        Self {
            state,
            ..Self::new(task)
        }
    }

    pub fn prepare<'a>(
        &'a mut self,
        task: &'a Task<'a>,
        input: &Image,
        stamp: Stamp,
    ) -> Pending<'a> {
        self.image = task.fallback;
        self.next = self.state;
        let fault = if stamp.invalid {
            Fault::Invalid
        } else if stamp.sequence != stamp.expected {
            Fault::Sequence
        } else {
            self.execute(task, input, stamp)
        };
        Pending {
            machine: self,
            task,
            stamp,
            fault,
        }
    }

    fn execute(&mut self, task: &Task<'_>, input: &Image, stamp: Stamp) -> Fault {
        let v = &mut self.regs;
        for (i, &op) in task.code.iter().enumerate() {
            v[i] = match op {
                Op::Clock(limit) => {
                    if self.state[CLOCK_ACTIVE] != 0
                        && (self.state[CLOCK_JOB] as u32).checked_add(1) != Some(stamp.expected)
                    {
                        return Fault::Sequence;
                    }
                    if stamp.start > limit || task.clock.is_some_and(|b| stamp.start > b.jitter) {
                        return Fault::Clock;
                    }
                    self.next[CLOCK_ACTIVE] = 1;
                    self.next[CLOCK_JOB] = stamp.expected as i32;
                    stamp.start as i32
                }
                Op::Input(p) => {
                    let n = p.read(input);
                    if n < p.low || n > p.high {
                        return Fault::Input;
                    }
                    n
                }
                Op::Old(k) => self.state[k as usize],
                Op::Const(n) => n,
                Op::Not(k) => 1 - v[k as usize],
                Op::Binary(b, l, r) => match b.apply(v[l as usize], v[r as usize]) {
                    Some(n) => n,
                    None => return Fault::Arithmetic,
                },
                Op::Select(c, t, f) => v[if v[c as usize] != 0 { t } else { f } as usize],
                Op::Next(k, a) => {
                    self.next[k as usize] = v[a as usize];
                    self.next[k as usize]
                }
                Op::Write(p, a) => {
                    p.write(&mut self.image, v[a as usize]);
                    p.read(&self.image)
                }
                Op::Require(a) => {
                    if v[a as usize] == 0 {
                        return Fault::Precondition;
                    }
                    0
                }
                Op::Ensure(a) => {
                    if v[a as usize] == 0 {
                        return Fault::Postcondition;
                    }
                    0
                }
                Op::Assert(a) => {
                    if v[a as usize] == 0 {
                        return Fault::Assertion;
                    }
                    0
                }
            }
        }
        Fault::Ok
    }
}

impl<'a> Pending<'a> {
    /// Call immediately before publication with time since nominal release.
    /// The reserved tail covers this check, the state update and actual handoff.
    pub fn finish(self, elapsed: u32) -> ResultFrame<'a> {
        let s = self.stamp;
        let t = self.task;
        let end = elapsed as u64 + t.commit as u64;
        let fault = if self.fault != Fault::Ok {
            self.fault
        } else if elapsed < s.start {
            Fault::Clock
        } else if end > t.deadline as u64
            || t.clock
                .is_some_and(|b| end - u64::from(s.start) > u64::from(b.work))
        {
            Fault::Late
        } else if end - s.start as u64 + s.age as u64 > t.fresh as u64 {
            Fault::Stale
        } else {
            Fault::Ok
        };
        if fault == Fault::Ok {
            self.machine.state = self.machine.next;
        } else {
            self.machine.state = t.initial;
            self.machine.image = t.fallback;
        }
        ResultFrame {
            output: &self.machine.image,
            fault,
        }
    }
}
