//! Encoder for the static, little-endian task image used by standalone targets.
use crate::{
    analyze,
    core::{image::MAGIC, Bin, Op},
    Check, Profile, Program,
};

fn tag(b: Bin) -> u8 {
    match b {
        Bin::Add => 16,
        Bin::Sub => 17,
        Bin::Mul => 18,
        Bin::Div => 19,
        Bin::Min => 20,
        Bin::Max => 21,
        Bin::Eq => 22,
        Bin::Ne => 23,
        Bin::Lt => 24,
        Bin::Le => 25,
        Bin::Gt => 26,
        Bin::Ge => 27,
        Bin::And => 28,
        Bin::Or => 29,
    }
}

pub fn words(p: &Program, h: &Profile) -> Check<Vec<u32>> {
    let report = analyze(p, h);
    report.require()?;
    let mut image = vec![
        MAGIC,
        p.period,
        h.phase,
        p.deadline,
        p.fresh,
        h.commit,
        p.code.len() as u32,
    ];
    for &op in &p.code {
        let (bytes, lo, hi, seed) = match op {
            Op::Clock(limit) => (
                [13, 0, 0, 0],
                h.jitter as i32,
                limit as i32,
                report.cost as i32,
            ),
            Op::Input(q) => ([if q.bit { 1 } else { 2 }, q.at, 0, 0], q.low, q.high, 0),
            Op::Old(s) => {
                let (l, r) = p.state_ranges[s as usize];
                ([3, s, 0, 0], l, r, p.initial[s as usize])
            }
            Op::Const(v) => ([4, 0, 0, 0], v, 0, 0),
            Op::Not(a) => ([5, a, 0, 0], 0, 0, 0),
            Op::Select(a, b, c) => ([6, a, b, c], 0, 0, 0),
            Op::Next(s, a) => {
                let (l, r) = p.state_ranges[s as usize];
                ([7, s, a, 0], l, r, 0)
            }
            Op::Write(q, a) => (
                [if q.bit { 8 } else { 9 }, q.at, a, 0],
                q.low,
                q.high,
                q.read(&p.fallback),
            ),
            Op::Assert(a) => ([10, a, 0, 0], 0, 0, 0),
            Op::Require(a) => ([11, a, 0, 0], 0, 0, 0),
            Op::Ensure(a) => ([12, a, 0, 0], 0, 0, 0),
            Op::Binary(b, l, r) => ([tag(b), l, r, 0], 0, 0, 0),
        };
        image.extend([u32::from_le_bytes(bytes), lo as u32, hi as u32, seed as u32]);
    }
    Ok(image)
}
