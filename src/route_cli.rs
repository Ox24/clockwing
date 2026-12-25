//! Native commands. Route analysis and trace semantics live in the
//! compiler library, so the browser uses the same implementation.
use clockwing_lang::{
    route::{Analysis, Route},
    Check,
};
use std::fmt::Write;
use std::path::Path;

pub fn run(args: &[String]) -> Check<String> {
    let usage = "expected ROUTE [--verify | --check Route.lean | --lean | --sweep | --replay TRACE | --lineage TRACE]";
    let path = args.first().ok_or(usage)?;
    let r = Route::parse(Path::new(path))?;
    if args[1..] == ["--sweep"] {
        return r.sweep();
    }
    let report = r.analyze()?;
    match &args[1..] {
        [] => Ok(report.report()),
        [flag] if flag == "--lean" => report.certificate(),
        [flag] if flag == "--verify" => verify(report, None),
        [flag, file] if flag == "--check" => verify(report, Some(file)),
        [flag, trace] if flag == "--replay" => report.replay(&super::read(trace)?),
        [flag, trace] if flag == "--lineage" => report.lineage(&super::read(trace)?),
        _ => Err(usage.into()),
    }
}

fn verify(report: Analysis<'_>, supplied: Option<&str>) -> Check<String> {
    let proof = report.certificate()?;
    if let Some(path) = supplied {
        super::delivery::compare(path, &proof)?;
    }
    let mut text = report.report();
    for (p, h) in report.entries() {
        super::verify(p, h).map_err(|e| format!("{} — {e}", p.name))?;
        writeln!(text, "{} · local Lean and Z3 obligations checked", p.name).unwrap();
    }
    let checked = super::checker("lean", &["--stdin"], proof)?;
    let declared = super::delivery::declarations(&checked)?;
    for item in report.claims() {
        if !declared.contains(item.as_str()) {
            return Err(format!("missing checked theorem {item}"));
        }
    }
    text.push_str("Lean · generation selection and age bounds for all integer releases checked\n");
    text.push_str(&checked);
    Ok(text)
}
