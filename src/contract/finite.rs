//! Direct enumeration for small contracts in the browser or CLI.
//! The limit charges each concrete program or candidate evaluation.
use super::*;

struct Axis {
    slot: usize,
    low: i32,
    high: i32,
    first: i32,
}

fn step(axes: &[Axis], r: &mut [i32]) -> bool {
    for axis in axes {
        let v = &mut r[axis.slot];
        *v = if *v == axis.high { axis.low } else { *v + 1 };
        if *v != axis.first {
            return true;
        }
    }
    false
}

fn axes(p: &Program) -> (Vec<Axis>, Vec<Axis>, Vec<i32>) {
    let mut contexts = vec![];
    let mut writes = vec![];
    let mut env = vec![0; p.code.len()];
    for (i, &op) in p.code.iter().enumerate() {
        if let Some((low, high)) = observation(p, op) {
            let first = match op {
                Op::Old(k) => p.initial[k as usize],
                _ => 0.clamp(low, high),
            };
            env[i] = first;
            contexts.push(Axis {
                slot: i,
                low,
                high,
                first,
            });
        }
        if let Some((low, high)) = destination(p, op) {
            writes.push(Axis {
                slot: i,
                low,
                high,
                first: 0,
            });
        }
    }
    // Visit the initialized states first. Vary observable outputs before
    // trying different private state updates.
    contexts.sort_by_key(|x| matches!(p.code[x.slot], Op::Old(_)));
    writes.sort_by_key(|x| matches!(p.code[x.slot], Op::Next(..)));
    (contexts, writes, env)
}

/// Check every combination of arguments and old cells, without choosing
/// alternative outputs. Unlike reachability this visits even unreachable
/// old states. Exhausting the budget is an explicit inconclusive result.
pub fn examine(source: &str, name: &str, limit: usize) -> Check<String> {
    examine_with(source, name, limit, |v| v.describe(None))
}

/// Format or save a concrete failure. Timeouts, empty domains and parse
/// errors never invoke the callback and can never produce a test.
pub fn examine_with(
    source: &str,
    name: &str,
    limit: usize,
    report: impl FnOnce(Violation<'_>) -> String,
) -> Check<String> {
    let (definitions, name) = crate::compiler::interface(source, name)?;
    let names = || {
        definitions
            .iter()
            .map(|p| p.name.as_str())
            .collect::<Vec<_>>()
            .join(", ")
    };
    let p = if name.is_empty() {
        if definitions.len() == 1 {
            &definitions[0]
        } else {
            definitions
                .iter()
                .find(|p| p.deadline != 0)
                .ok_or_else(|| format!("Choose a function from {}", names()))?
        }
    } else {
        definitions
            .iter()
            .find(|p| p.name == name)
            .ok_or_else(|| format!("No function '{name}'. Choose from {}", names()))?
    };
    let (observations, _, mut env) = axes(p);
    let count = observations.iter().try_fold(1u128, |acc, a| {
        acc.checked_mul((i64::from(a.high) - i64::from(a.low) + 1) as u128)
    });
    let mut result = vec![0; p.code.len()];
    let (mut allowed, mut trials) = (0, 0);
    let empty = "empty precondition domain at initialization";
    loop {
        if allowed == 0 && !seeded(p, &env) {
            return Err(empty.into());
        }
        if trials >= limit {
            let domain = count.map_or_else(|| "at least 2^128".into(), |n| n.to_string());
            return Err(format!("INCONCLUSIVE · {} · examined {trials} of {domain} cases. Use 'clockwing verify' for a symbolic check and proof.",p.name));
        }
        trials += 1;
        match evaluate(p, &env, None, &mut result) {
            Err(pc) => {
                return Err(report(Violation {
                    program: p,
                    source: Some(source),
                    context: &env,
                    pc,
                }))
            }
            Ok(true) => allowed += 1,
            Ok(false) => (),
        }
        if !step(&observations, &mut env) {
            break;
        }
    }
    if allowed == 0 {
        return Err(empty.into());
    }
    Ok(format!("{} · {trials} cases · {allowed} admitted · {} excluded by preconditions\nAll declared arguments and prior states checked. Functional enumeration only. No timing claim.",p.name,trials-allowed))
}

pub fn explore(p: &Program, scope: Scope, limit: usize) -> Check<String> {
    let (contexts, mut writes, mut env) = axes(p);
    let mut actual = vec![0; p.code.len()];
    let mut candidate = actual.clone();
    let mut try_values = actual.clone();
    let mut start = false;
    let (mut checked, mut allowed) = (0, 0);
    let mut evaluations = 0;
    let budget = || {
        format!("INCONCLUSIVE after {limit} evaluations. Use the symbolic contract check for larger domains.")
    };
    loop {
        // Source observations are the fastest axes, so reaching a new old
        // state closes the entire initial-state search.
        if !start && !seeded(p, &env) {
            return Err(
                "No admissible input at initialization. A uniqueness claim would be vacuous."
                    .into(),
            );
        }
        if evaluations >= limit {
            return Err(budget());
        }
        evaluations += 1;
        match evaluate(p, &env, None, &mut actual) {
            Err(pc) => {
                return Err(format!(
                    "The program violates its own contract on line {}.\nConditions · {}\n\
                     Check the implementation first. The state may be unreachable.",
                    p.lines[pc],
                    row(p, &env, true)
                ))
            }
            Ok(false) => (),
            Ok(true) => {
                checked += 1;
                allowed += 1;
                start |= seeded(p, &env);
                try_values.copy_from_slice(&actual);
                for axis in &mut writes {
                    axis.first = actual[axis.slot];
                }
                // The first assignment, the actual result, was checked
                // above. Visit all remaining writer tuples exactly once.
                while step(&writes, &mut try_values) {
                    if evaluations >= limit {
                        return Err(budget());
                    }
                    evaluations += 1;
                    if evaluate(p, &env, Some(&try_values), &mut candidate) != Ok(true) {
                        continue;
                    }
                    allowed += 1;
                    if writes
                        .iter()
                        .any(|a| scope.differs(p, a.slot, &candidate, &actual))
                    {
                        let pair = Different {
                            context: env,
                            actual,
                            alternative: candidate,
                        };
                        return Ok(format!(
                            "{}\nOne counterexample suffices. This search stops here.",
                            pair.describe(p, scope)
                        ));
                    }
                }
            }
        }
        if !step(&contexts, &mut env) {
            break;
        }
    }
    if !start {
        return Err(
            "No admissible input at initialization. A uniqueness claim would be vacuous.".into(),
        );
    }
    Ok(format!("The contract determines the {}.\n{checked} admitted contexts · {allowed} permitted assignments · {evaluations} evaluations\nExhaustive over declared ranges. Only successful source reactions are considered.",scope.label()))
}

/// Enumerate writer assignments for a particular context. The first
/// column says which row the implementation actually computes, which
/// alternatives are equally legal, and which constraints exclude a row.
/// Inputs use declaration order, then old state in cell order. A clocked
/// program takes its snapshot offset before those values.
pub fn cases(p: &Program, raw: &str) -> Check<String> {
    table(p, raw, None)
}

/// Evaluate just one proposed assignment. This does not require the
/// product of the result ranges to be enumerable.
pub fn candidate(p: &Program, raw: &str, values: &str) -> Check<String> {
    table(p, raw, Some(values))
}

fn table(p: &Program, raw: &str, values: Option<&str>) -> Check<String> {
    let mut env = vec![0; p.code.len()];
    let mut reads = vec![];
    let mut writes = vec![];
    for (i, &op) in p.code.iter().enumerate() {
        let key = match op {
            Op::Clock(_) => Some(0),
            Op::Input(q) => Some(1 + p.inputs.iter().position(|x| x.1 == q).unwrap()),
            Op::Old(k) => Some(1 + p.inputs.len() + k as usize),
            _ => None,
        };
        if let Some(k) = key {
            reads.push((k, i));
        }
        if let Some((low, high)) = destination(p, op) {
            writes.push(Axis {
                slot: i,
                low,
                high,
                first: low,
            });
        }
    }
    reads.sort();
    let fields = if raw.trim().is_empty() {
        Vec::new()
    } else {
        raw.split(',').map(str::trim).collect()
    };
    if fields.len() != reads.len() {
        let names = reads
            .iter()
            .map(|&(_, i)| name(p, p.code[i]))
            .collect::<Vec<_>>()
            .join(", ");
        return Err(format!(
            "Expected {} values in this order · {names}",
            reads.len()
        ));
    }
    for (txt, (_, i)) in fields.iter().zip(reads) {
        let op = p.code[i];
        let (lo, hi) = observation(p, op).unwrap();
        let value = txt
            .parse::<i32>()
            .ok()
            .filter(|v| (lo..=hi).contains(v))
            .ok_or_else(|| format!("{} requires an integer in [{lo}, {hi}]", name(p, op)))?;
        env[i] = value;
    }
    let mut actual = vec![0; p.code.len()];
    match evaluate(p, &env, None, &mut actual) {
        Ok(true) => (),
        Ok(false) => return Err("The case violates a precondition.".into()),
        Err(pc) => {
            return Err(format!(
                "The implementation violates a constraint on line {}.",
                p.lines[pc]
            ))
        }
    }
    writes.sort_by_key(|axis| match p.code[axis.slot] {
        Op::Write(q, _) => p.outputs.iter().position(|f| f.1 == q).unwrap(),
        Op::Next(k, _) => p.outputs.len() + k as usize,
        _ => unreachable!(),
    });
    let mut table = "status".to_string();
    let mut choices = vec![0; p.code.len()];
    let provided = values.map(|text| text.split(',').map(str::trim).collect::<Vec<_>>());
    if provided.as_ref().is_some_and(|xs| xs.len() != writes.len()) {
        let labels = writes
            .iter()
            .map(|a| name(p, p.code[a.slot]))
            .collect::<Vec<_>>()
            .join(", ");
        return Err(format!(
            "Expected {} candidate values in this order · {labels}",
            writes.len()
        ));
    }
    let mut total = 1u64;
    for (i, a) in writes.iter().enumerate() {
        total = total.saturating_mul((i64::from(a.high) - i64::from(a.low) + 1) as u64);
        if provided.is_none() && total > 4096 {
            return Err(
                "This table exceeds 4,096 assignments. Use --candidate VALUES or the symbolic contract check.".into(),
            );
        }
        let label = name(p, p.code[a.slot]);
        choices[a.slot] = if let Some(fields) = &provided {
            fields[i]
                .parse::<i32>()
                .ok()
                .filter(|n| (a.low..=a.high).contains(n))
                .ok_or_else(|| format!("{label} requires an integer in [{}, {}]", a.low, a.high))?
        } else {
            a.first
        };
        write!(table, "\t{label}").unwrap();
    }
    table.push('\n');
    let mut scratch = actual.clone();
    loop {
        let verdict = match evaluate(p, &env, Some(&choices), &mut scratch) {
            Ok(true) if writes.iter().all(|a| choices[a.slot] == actual[a.slot]) => {
                "program".into()
            }
            Ok(true) => "permitted".into(),
            Ok(false) => "precondition".into(),
            Err(pc) => format!("excluded at line {}", p.lines[pc]),
        };
        table.push_str(&verdict);
        for a in &writes {
            write!(table, "\t{}", choices[a.slot]).unwrap();
        }
        table.push('\n');
        if table.len() > 1024 * 1024 {
            return Err("Table exceeds 1 MiB. Use the symbolic contract check.".into());
        }
        if provided.is_some() || !step(&writes, &mut choices) {
            break;
        }
    }
    Ok(table)
}
