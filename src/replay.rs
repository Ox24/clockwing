use crate::{analyze, core::*, Check, Profile, Program};
use std::fmt::Write;

pub fn replay(p: &Program, h: &Profile, trace: &str) -> Check<String> {
    analyze(p, h).require()?;
    let task = p.task(h.commit);
    let mut machine = Machine::new(&task);
    let mut s = String::from("cycle fault");
    for (name, _) in &p.outputs {
        write!(s, " {name}").unwrap();
    }
    for name in &p.states {
        write!(s, " @{name}").unwrap();
    }
    s.push('\n');
    let mut rows = 0;
    for (i, line) in trace.lines().enumerate() {
        let cols: Vec<_> = line.split('#').next().unwrap().split_whitespace().collect();
        if cols.is_empty() {
            continue;
        }
        let err = || {
            format!(
                "trace line {} — expected cycle seq valid age start elapsed and {} inputs",
                i + 1,
                p.inputs.len()
            )
        };
        if cols.len() != 6 + p.inputs.len() || !matches!(cols[2], "0" | "1") {
            return Err(err());
        }
        let read = |k: usize| cols[k].parse::<u32>().map_err(|_| err());
        let stamp = Stamp {
            expected: read(0)?,
            sequence: read(1)?,
            invalid: cols[2] == "0",
            age: read(3)?,
            start: read(4)?,
        };
        let values = cols[6..]
            .iter()
            .map(|w| w.parse().map_err(|_| err()))
            .collect::<Check<Vec<i32>>>()?;
        let image = p.image(&values)?;
        let result = machine.prepare(&task, &image, stamp).finish(read(5)?);
        write!(s, "{} {:?}", stamp.expected, result.fault).unwrap();
        for (_, port) in &p.outputs {
            write!(s, " {}", port.read(result.output)).unwrap();
        }
        for cell in &machine.state()[..p.states.len()] {
            write!(s, " {cell}").unwrap();
        }
        s.push('\n');
        rows += 1;
    }
    if rows == 0 {
        return Err("empty trace".into());
    }
    Ok(s)
}
