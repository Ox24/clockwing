//! Group ordinary library checks in one kernel invocation. No compiler
//! artifacts or previously supplied Lean environments are loaded.
use super::{checker, delivery, units, Check, HELP};
use clockwing_lang::contract::{Group, LibrarySource};
use std::fmt::Write;

pub(super) fn run(args: &[String]) -> Check<String> {
    let mut files = vec![&args[0]];
    let mut rest = &args[1..];
    while let [flag, path, tail @ ..] = rest {
        if flag != "--with" {
            break;
        }
        if files.len() >= 8 {
            return Err("at most 8 documents per proof group".into());
        }
        files.push(path);
        rest = tail;
    }
    let fresh = rest.first().is_some_and(|s| s == "--fresh");
    if fresh {
        rest = &rest[1..];
    }
    let flags = rest.iter().map(String::as_str).collect::<Vec<_>>();
    let check = match flags.as_slice() {
        [] | ["--lean" | "--plan"] => None,
        ["--check", path] => Some(*path),
        _ => return Err(HELP.into()),
    };
    let inputs = files
        .iter()
        .map(|s| units::read(s))
        .collect::<Check<Vec<_>>>()?;
    let docs = inputs
        .iter()
        .map(|x| match x {
            units::Unit::Single(_, s) => LibrarySource::Text(s),
            units::Unit::Multiple(_, p) => LibrarySource::Project(p),
        })
        .collect::<Vec<_>>();
    let group = Group::new(&docs, fresh)?;
    if flags == ["--plan"] {
        return Ok(group.plan());
    }
    let script = group.proof(
        |q| checker("z3", &["-T:20", "-in"], q),
        |i, p| {
            inputs[i]
                .feasible(p, None)
                .map_err(|why| inputs[i].locate(why))
        },
    )?;
    if flags == ["--lean"] {
        return Ok(script);
    }
    if let Some(path) = check {
        delivery::compare(path, &script)?;
    }
    let log = checker("lean", &["--tstack=65536", "-j1", "--stdin"], script)?;
    let checked = delivery::declarations(&log)?;
    let mut report = String::new();
    for (i, path) in files.iter().enumerate() {
        let n = i + 1;
        let require = |name: &str| -> Check<()> {
            let item = format!("GroupProof.Document{n}.{name}");
            if !checked.contains(item.as_str()) {
                return Err(format!("missing checked theorem {item}"));
            }
            Ok(())
        };
        for claim in [
            "expanded",
            "verified",
            "retained",
            "invariants",
            "sharing",
            "slots",
        ] {
            require(&format!("LibraryProof.{claim}"))?;
        }
        if group.project(i) {
            require("ProjectProof.linked")?;
            require("ProjectProof.verified")?;
        }
        writeln!(
            report,
            "Document {n} · {path} · GroupProof.Document{n}.LibraryProof.verified"
        )
        .unwrap();
        if let Some(from) = group.donor(i) {
            require("LibraryProof.reused")?;
            writeln!(
                report,
                "  GroupProof.Document{n}.LibraryProof.reused · from document {}",
                from + 1
            )
            .unwrap();
        }
    }
    let total = group.total();
    let reused = group.reused();
    writeln!(
        report,
        "{total} definitions · {} fresh · {reused} reused · {} documents",
        total - reused,
        group.size()
    )
    .unwrap();
    report.push_str("Lean checked every function against its source. Verify each deployment and guest separately.");
    Ok(report)
}
