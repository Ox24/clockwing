//! History of the value reaching an output in uninterrupted,
//! successful execution. Initial constants have no sample provenance.
//! Use both arms of a select. Fault, reset and timing decisions are separate.
use super::model::{select, Clock, Wire};
use clockwing_lang::{
    core::{Op, STATES},
    Program,
};

/// For clocked tasks use weighted windows. Otherwise register dependencies
/// are the current input bit and one bit per old cell.
/// Follow each referenced cell through its writer one scan earlier. A path
/// past the number of cells contains a cycle, so there is no finite certificate.
pub fn depth(p: &Program) -> Option<i64> {
    if p.clock().is_some() {
        return clockwing_lang::lookback::lookback(p).map(|w| w.depth);
    }
    let mut regs = Vec::<u32>::new();
    let mut writers = [0_u32; STATES];
    let mut output = 0;
    for op in &p.code {
        let reg = |i: u8| regs[i as usize];
        let deps = match *op {
            Op::Input(_) => 1 << STATES,
            Op::Old(k) => 1 << k,
            Op::Const(_) | Op::Clock(_) | Op::Require(_) | Op::Assert(_) | Op::Ensure(_) => 0,
            Op::Not(r) => reg(r),
            Op::Binary(_, x, y) => reg(x) | reg(y),
            Op::Select(test, x, y) => reg(test) | reg(x) | reg(y),
            Op::Next(k, r) => {
                writers[k as usize] = reg(r);
                reg(r)
            }
            Op::Write(_, r) => {
                output |= reg(r);
                reg(r)
            }
        };
        regs.push(deps);
    }
    let mut bound = 0;
    let mut deps = output;
    for n in 0..=p.states.len() {
        if deps & (1 << STATES) != 0 {
            bound = n;
        }
        if deps & ((1 << STATES) - 1) == 0 {
            return Some(bound as i64);
        }
        let prior = deps;
        deps = 0;
        for (i, &w) in writers.iter().enumerate() {
            if prior & (1 << i) != 0 {
                deps |= w;
            }
        }
    }
    None
}

/// Sender selection is monotone. At each step use the oldest possible
/// contributing input, even if a particular branch would ignore it.
pub fn oldest(c: &[Clock], w: &[Wire], end: usize, mut job: i64) -> Option<i64> {
    for k in (1..=end).rev() {
        let at = c[k].release(job - c[k].depth?);
        job = select(c[k - 1], c[k], w[k - 1], at).index;
    }
    Some(c[0].release(job - c[0].depth?) - c[0].error)
}
