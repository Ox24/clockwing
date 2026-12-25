//! The first evaluation implements the program. The second keeps the same
//! context and frees each destination. Their observable results must differ.
//! A concrete witness is checked again with the integer evaluator.
use super::*;
use crate::smt;
use std::collections::BTreeMap;

fn constraints(p: &Program, scope: Scope, require_initial: bool, alternative: bool) -> String {
    let mut s = smt::PRELUDE.to_string();
    let mut goals = smt::evaluate(&mut s, p, false);
    if require_initial {
        smt::initial(&mut s, p);
    }
    if alternative {
        goals.extend(smt::evaluate(&mut s, p, true));
        let changes =
            p.code
                .iter()
                .enumerate()
                .filter(|&(_, &op)| scope.observes(op))
                .map(|(i, _)| {
                    let view = |prefix| {
                        scope.tags(p, i).iter().rev().fold(
                            format!("{prefix}{i}"),
                            |v, (tag, expected)| {
                                format!("(ite (= {prefix}{tag} {expected}) {v} 0)")
                            },
                        )
                    };
                    format!("(distinct {} {})", view('v'), view('w'))
                })
                .collect::<Vec<_>>()
                .join(" ");
        writeln!(s, "(assert (or false {changes}))").unwrap();
    }
    writeln!(s, "(assert (and true {}))\n(check-sat)", goals.join("\n  ")).unwrap();
    s
}

/// This question is meaningful only after an independent conformance and
/// initial feasibility check. A satisfiable model exhibits an alternative.
pub fn query(p: &Program, scope: Scope) -> String {
    constraints(p, scope, false, true)
}

fn parse(text: &str, names: &[String]) -> Check<Vec<i32>> {
    // The requested terms are all integer constants. Accept decimal values
    // and Z3's parenthesized negative numerals, with no partial assignment.
    let tokens = text.replace('(', " ( ").replace(')', " ) ");
    let mut words = tokens.split_whitespace();
    let bad = "unexpected integer model from Z3";
    if words.next() != Some("sat") || words.next() != Some("(") {
        return Err(bad.into());
    }
    let mut values = BTreeMap::new();
    while let Some(t) = words.next() {
        if t == ")" {
            if words.next().is_some() || values.len() != names.len() {
                return Err(bad.into());
            }
            return names
                .iter()
                .map(|n| values.get(n.as_str()).copied().ok_or_else(|| bad.into()))
                .collect();
        }
        if t != "(" {
            return Err(bad.into());
        }
        let name = words.next().ok_or(bad)?;
        let raw = words.next().ok_or(bad)?;
        let value = if raw == "(" {
            if words.next() != Some("-") {
                return Err(bad.into());
            }
            let magnitude = words.next().ok_or(bad)?;
            if words.next() != Some(")") {
                return Err(bad.into());
            }
            format!("-{magnitude}")
        } else {
            raw.to_string()
        };
        if !value
            .strip_prefix('-')
            .unwrap_or(&value)
            .bytes()
            .all(|c| c.is_ascii_digit())
        {
            return Err(bad.into());
        }
        let value = value.parse::<i32>().map_err(|_| bad)?;
        if words.next() != Some(")") || values.insert(name, value).is_some() {
            return Err(bad.into());
        }
    }
    Err(bad.into())
}

fn ask(
    p: &Program,
    scope: Scope,
    initial: bool,
    alternative: bool,
    solve: &mut impl FnMut(String) -> Check<String>,
) -> Check<Option<Different>> {
    let mut question = constraints(p, scope, initial, alternative);
    match solve(question.clone())?.trim() {
        "unsat" => return Ok(None),
        "sat" => (),
        reply => {
            return Err(format!(
                "Contract analysis inconclusive. Solver replied {reply}"
            ))
        }
    }
    let mut slots = vec![];
    let mut names = vec![];
    for (i, &op) in p.code.iter().enumerate() {
        if observation(p, op).is_some() {
            names.push(format!("v{i}"));
            slots.push((false, i));
        } else if alternative && destination(p, op).is_some() {
            names.push(format!("w{i}"));
            slots.push((true, i));
        }
    }
    let mut context = vec![0; p.code.len()];
    let mut choices = context.clone();
    if !names.is_empty() {
        writeln!(question, "(get-value ({}))", names.join(" ")).unwrap();
        let data = parse(&solve(question)?, &names)?;
        for ((target, i), v) in slots.into_iter().zip(data) {
            if target {
                choices[i] = v;
            } else {
                context[i] = v;
            }
        }
    }
    let mut actual = vec![0; p.code.len()];
    if (initial && !seeded(p, &context)) || evaluate(p, &context, None, &mut actual) != Ok(true) {
        return Err("Solver input failed concrete replay".into());
    }
    let mut other = actual.clone();
    if alternative
        && (evaluate(p, &context, Some(&choices), &mut other) != Ok(true)
            || !p
                .code
                .iter()
                .enumerate()
                .any(|(i, _)| scope.differs(p, i, &actual, &other)))
    {
        return Err("Solver alternative failed concrete replay".into());
    }
    Ok(Some(Different {
        context,
        actual,
        alternative: other,
    }))
}

/// Fetch only the observations. Derive named checks, outputs and successor
/// cells by integer replay, without trusting a second copy of the model.
pub fn counterexample(
    p: &Program,
    source: Option<&str>,
    solve: impl FnMut(String) -> Check<String>,
) -> Check<String> {
    counterexample_with(p, source, solve, |v| v.describe(None))
}

/// Interpret only an in-domain, independently reproduced failing model.
/// The callback has no access to unvalidated solver text.
pub fn counterexample_with(
    p: &Program,
    source: Option<&str>,
    mut solve: impl FnMut(String) -> Check<String>,
    report: impl FnOnce(Violation<'_>) -> String,
) -> Check<String> {
    let ids: Vec<_> = p
        .code
        .iter()
        .enumerate()
        .filter(|&(_, &op)| observation(p, op).is_some())
        .map(|(i, _)| i)
        .collect();
    let names: Vec<_> = ids.iter().map(|i| format!("v{i}")).collect();
    let mut question = smt::smt(p);
    writeln!(question, "(echo \"replay-model\")").unwrap();
    if !names.is_empty() {
        writeln!(question, "(get-value ({}))", names.join(" ")).unwrap()
    }
    let result = solve(question)?;
    let (printed, numeric) = result
        .split_once("replay-model")
        .ok_or("missing replay data")?;
    if !printed.split_whitespace().eq(["sat", "sat"])
        || (names.is_empty() && !numeric.trim().is_empty())
    {
        return Err("unexpected solver response to counterexample request".into());
    }
    let mut context = vec![0; p.code.len()];
    if !names.is_empty() {
        for (i, v) in ids
            .into_iter()
            .zip(parse(&format!("sat {numeric}"), &names)?)
        {
            context[i] = v;
        }
    }
    for (i, &op) in p.code.iter().enumerate() {
        if observation(p, op).is_some_and(|(lo, hi)| !(lo..=hi).contains(&context[i])) {
            return Err("solver observation out of range".into());
        }
    }
    let mut replayed = vec![0; p.code.len()];
    let pc = evaluate(p, &context, None, &mut replayed)
        .err()
        .ok_or("solver witness failed concrete replay")?;
    let why = report(Violation {
        program: p,
        source,
        context: &context,
        pc,
    });
    let complete = matches!(p.code[pc], Op::Assert(_) | Op::Ensure(_));
    let values = smt::labels(p)
        .into_iter()
        .filter(|(_, slot)| complete || *slot < pc)
        .map(|(name, slot)| format!("({name} {})", replayed[slot]))
        .collect::<Vec<_>>()
        .join("\n");
    Ok(format!(
        "{why}\nReplayed values · 0 marks a failed check. Proposed writes are discarded.\n{values}"
    ))
}

pub fn analyze(
    p: &Program,
    scope: Scope,
    mut solve: impl FnMut(String) -> Check<String>,
) -> Check<Analysis<'_>> {
    let checks = solve(smt::smt(p))?;
    match checks.split_whitespace().collect::<Vec<_>>().as_slice() {
        ["sat", "unsat"] => (),
        ["unsat", _] => {
            return Err(
                "No admissible input at initialization. A uniqueness claim would be vacuous."
                    .into(),
            )
        }
        ["sat", "sat"] => {
            return Err(
                "The program fails its own contract. Check conformance with verify first.".into(),
            )
        }
        _ => {
            return Err(format!(
                "Conformance check inconclusive. Solver replied {checks}"
            ))
        }
    }
    // Prefer an admissible first invocation. A later witness may describe
    // a previous state that the actual program never reaches.
    let different = match ask(p, scope, true, true, &mut solve)? {
        Some(pair) => Some(pair),
        None => ask(p, scope, false, true, &mut solve)?,
    };
    let initial = match &different {
        Some(pair) if seeded(p, &pair.context) => pair.context.clone(),
        _ => {
            ask(p, scope, true, false, &mut solve)?
                .ok_or("Missing admissible first input")?
                .context
        }
    };
    Ok(Analysis {
        program: p,
        scope,
        initial,
        different,
    })
}

pub(super) fn initial_witness(
    p: &Program,
    solve: &mut impl FnMut(String) -> Check<String>,
) -> Check<Vec<i32>> {
    Ok(ask(p, Scope::Transition, true, false, solve)?
        .ok_or("no admissible first invocation")?
        .context)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn exact_models() {
        let names = ["v0".to_string(), "w3".to_string()];
        assert_eq!(
            parse("sat\n((w3 (- 2147483648)) (v0 10))", &names).unwrap(),
            [10, i32::MIN]
        );
        for bad in [
            "sat ((v0 1))",
            "sat ((v0 1)(v0 0))",
            "sat ((v0 1)(w3 2147483648))",
            "sat ((v0 1)(w3 0)) junk",
            "sat ((v0 1)(x 0))",
            "unknown",
            "sat ((v0 1)(w3 0)",
        ] {
            assert!(parse(bad, &names).is_err(), "{bad}");
        }
    }
}
