//! A history clause bounds dependence on state before a common suffix.
//! Index zero means that the current arguments alone determine the
//! returned fields, conditional on both invocations succeeding. Checks,
//! fault selection, and the next state are deliberately separate.
use super::{Bin, Check, Op, Program, STATES};

/// Bit k means that varying old cell k may affect this register. This
/// is an over-approximation even when a branch is never taken. The
/// independent Lean reader propagates agreement in the opposite direction.
fn transfer(code: &[Op]) -> (u16, [u16; STATES]) {
    let mut regs = [0u16; 256];
    let mut writes = std::array::from_fn(|k| 1u16 << k);
    let mut result = 0;
    for (pc, op) in code.iter().enumerate() {
        let reg = |i: u8| regs[usize::from(i)];
        regs[pc] = match *op {
            Op::Input(_)
            | Op::Const(_)
            | Op::Clock(_)
            | Op::Require(_)
            | Op::Assert(_)
            | Op::Ensure(_) => 0,
            Op::Old(k) => 1 << k,
            Op::Not(i) => reg(i),
            // The register is the same in this call, irrespective of how
            // the two calls differ. Never drop an instruction or a check.
            Op::Binary(
                Bin::Sub | Bin::Eq | Bin::Ne | Bin::Lt | Bin::Le | Bin::Gt | Bin::Ge,
                i,
                j,
            ) if i == j => 0,
            Op::Binary(_, i, j) => reg(i) | reg(j),
            Op::Select(c, i, j) => reg(c) | reg(i) | reg(j),
            Op::Next(k, i) => {
                writes[usize::from(k)] = reg(i);
                reg(i)
            }
            Op::Write(_, i) => {
                result |= reg(i);
                reg(i)
            }
        };
    }
    (result, writes)
}

fn prior(mut mask: u16, writers: &[u16; STATES]) -> u16 {
    let mut old = 0;
    while mask != 0 {
        let cell = mask.trailing_zeros() as usize;
        old |= writers[cell];
        mask &= mask - 1;
    }
    old
}

pub(super) fn check(p: &Program, limit: usize, line: usize) -> Check<()> {
    let (mut mask, writers) = transfer(&p.code);
    for _ in 0..limit {
        mask = prior(mask, &writers);
    }
    if mask == 0 {
        return Ok(());
    }
    let old = p
        .states
        .iter()
        .enumerate()
        .filter_map(|(i, name)| (mask & (1 << i) != 0).then_some(name.as_str()))
        .collect::<Vec<_>>()
        .join(", ");
    let mut remedy = "no finite bound was established by the dependency check".to_owned();
    for depth in limit + 1..=STATES {
        mask = prior(mask, &writers);
        if mask == 0 {
            remedy = format!("the first sufficient declaration is 'history {depth}'");
            break;
        }
    }
    Err(format!(
        "line {line} — '{}' cannot establish history {limit}. A result may still depend on earlier state ({old}). {remedy}",
        p.name
    ))
}
