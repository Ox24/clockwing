//! Expansion of a compiler-generated CWV1 image, evaluated at compile time.
//! This is not a loader for untrusted code. Use only in a const initializer
//! after comparing the generated words with the checked Lean instance.
use super::{Bin, ClockBudget, Image, Op, Port, State, Task, CLOCK_ACTIVE, SLOTS, STATES};

pub const MAGIC: u32 = u32::from_le_bytes(*b"CWV1");
pub const HEADER: usize = 7;

pub struct Object<const N: usize> {
    pub period: u32,
    pub phase: u32,
    deadline: u32,
    fresh: u32,
    commit: u32,
    clock: Option<ClockBudget>,
    code: [Op; N],
    initial: State,
    fallback: Image,
}

impl<const N: usize> Object<N> {
    pub const fn task(&self) -> Task<'_> {
        Task {
            code: &self.code,
            initial: self.initial,
            fallback: self.fallback,
            deadline: self.deadline,
            fresh: self.fresh,
            commit: self.commit,
            clock: self.clock,
        }
    }

    pub const fn expand(words: &[u32]) -> Self {
        assert!(N > 0 && N <= SLOTS && words.len() == HEADER + 4 * N);
        assert!(words[0] == MAGIC && words[6] as usize == N);
        assert!(words[2] < words[1] && 0 < words[3] && words[3] <= words[1]);
        assert!(words[4] > 0 && 0 < words[5] && words[5] <= words[3]);
        let mut obj = Self {
            period: words[1],
            phase: words[2],
            deadline: words[3],
            fresh: words[4],
            commit: words[5],
            clock: None,
            code: [Op::Const(0); N],
            initial: [0; STATES],
            fallback: [0; 128],
        };
        let mut n = 0;
        let cells = if (words[HEADER] & 255) == 13 {
            CLOCK_ACTIVE
        } else {
            STATES
        };
        while n < N {
            let at = HEADER + n * 4;
            let [tag, a, b, c] = words[at].to_le_bytes();
            let low = words[at + 1] as i32;
            let high = words[at + 2] as i32;
            let seed = words[at + 3] as i32;
            let i = a as usize;
            let prior = i < n;
            let port = Port {
                at: a,
                bit: tag == 1 || tag == 8,
                low,
                high,
            };
            if matches!(tag, 1 | 2 | 8 | 9) {
                assert!(low <= high);
                if port.bit {
                    assert!(i < 128 && low == 0 && high == 1);
                } else {
                    assert!(i <= 124);
                }
            }
            obj.code[n] = match tag {
                1 | 2 => Op::Input(port),
                3 => {
                    assert!(i < cells && low <= seed && seed <= high);
                    obj.initial[i] = seed;
                    Op::Old(a)
                }
                4 => Op::Const(low),
                5 => {
                    assert!(prior);
                    Op::Not(a)
                }
                6 => {
                    assert!(prior && (b as usize) < n && (c as usize) < n);
                    Op::Select(a, b, c)
                }
                7 => {
                    assert!(i < cells && (b as usize) < n && low <= high);
                    Op::Next(a, b)
                }
                8 | 9 => {
                    assert!((b as usize) < n && low <= seed && seed <= high);
                    let raw = seed.to_le_bytes();
                    obj.fallback[i] = raw[0];
                    if !port.bit {
                        obj.fallback[i + 1] = raw[1];
                        obj.fallback[i + 2] = raw[2];
                        obj.fallback[i + 3] = raw[3];
                    }
                    Op::Write(port, b)
                }
                10 => {
                    assert!(prior);
                    Op::Assert(a)
                }
                11 => {
                    assert!(prior);
                    Op::Require(a)
                }
                12 => {
                    assert!(prior);
                    Op::Ensure(a)
                }
                13 => {
                    assert!(n == 0 && words[at] == 13 && low >= 0 && low <= high);
                    let jitter = low as u32;
                    let work = words[at + 3];
                    assert!((high as u32) < obj.deadline);
                    assert!(work >= obj.commit && work <= obj.deadline - jitter);
                    obj.clock = Some(ClockBudget { jitter, work });
                    Op::Clock(high as u32)
                }
                16..=29 => {
                    assert!(prior && (b as usize) < n);
                    let op = match tag {
                        16 => Bin::Add,
                        17 => Bin::Sub,
                        18 => Bin::Mul,
                        19 => Bin::Div,
                        20 => Bin::Min,
                        21 => Bin::Max,
                        22 => Bin::Eq,
                        23 => Bin::Ne,
                        24 => Bin::Lt,
                        25 => Bin::Le,
                        26 => Bin::Gt,
                        27 => Bin::Ge,
                        28 => Bin::And,
                        29 => Bin::Or,
                        _ => unreachable!(),
                    };
                    Op::Binary(op, a, b)
                }
                _ => panic!("invalid CWV1 instruction"),
            };
            n += 1;
        }
        obj
    }
}
