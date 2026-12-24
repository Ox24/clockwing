use super::{checker, delivery, HELP};
use clockwing_lang::{
    contract::{analyze, explore, query, Scope, MAX_CASES},
    Check, Program,
};

pub(super) fn run(p: &Program, source: &str, rest: &[String]) -> Check<String> {
    let options = rest.iter().map(String::as_str).collect::<Vec<_>>();
    let (scope, args) = match options.as_slice() {
        ["--state", "--packed", tail @ ..] | ["--packed", "--state", tail @ ..] => {
            (Scope::PackedTransition, tail)
        }
        ["--packed", tail @ ..] => (Scope::PackedOutputs, tail),
        ["--state", tail @ ..] => (Scope::Transition, tail),
        tail => (Scope::Outputs, tail),
    };
    match args {
        ["--case", raw] if scope == Scope::Outputs => {
            return clockwing_lang::contract::cases(p, raw)
        }
        ["--case", raw, "--candidate", values] if scope == Scope::Outputs => {
            return clockwing_lang::contract::candidate(p, raw, values)
        }
        ["--finite"] => return explore(p, scope, MAX_CASES),
        ["--smt"] => return Ok(query(p, scope)),
        [] | ["--lean" | "--verify" | "--require-unique"] | ["--check", _] => (),
        _ => return Err(HELP.into()),
    }
    let report = analyze(p, scope, |s| checker("z3", &["-T:20", "-in"], s))?;
    let result = report.describe();
    if args.is_empty() {
        return Ok(format!(
            "{result}\nZ3 analysis of successful reactions. Use --verify for a Lean proof."
        ));
    }
    let script = report.lean(source);
    if args == ["--lean"] {
        return Ok(script);
    }
    if let ["--check", path] = args {
        delivery::compare(path, &script)?;
    }
    let log = checker("lean", &["--tstack=65536", "-j1", "--stdin"], script)?;
    let names = delivery::declarations(&log)?;
    let theorem = if report.determined() {
        "Determinacy.determined"
    } else {
        "Determinacy.alternatives"
    };
    for k in [
        "Scan.shape",
        "Scan.layout",
        "Scan.bridge",
        "Scan.correct",
        "Determinacy.initial",
        "Determinacy.parsed",
        "Determinacy.valid",
        "Determinacy.interpretation",
        "Determinacy.values",
        theorem,
    ] {
        if !names.contains(k) {
            return Err(format!("Missing Lean declaration {k}"));
        }
    }
    let summary = format!("{result}\nLean checked conformance, nonempty initial conditions and {theorem} for the supplied source.\nScope is one successful reaction, with no deadline or physical safety claim.");
    if args == ["--require-unique"] && !report.determined() {
        return Err(format!(
            "Contract does not determine the requested results.\n{summary}"
        ));
    }
    Ok(summary)
}
