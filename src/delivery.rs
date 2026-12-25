//! Verify an external file without executing any controller or proof text
//! supplied by the caller. Only a regenerated Lean script goes to stdin.
use super::units::Unit;
use super::{checker, feasible, HELP};
use clockwing_lang::project::Claim;
use clockwing_lang::{
    refine::{self, Bounds},
    Check, Profile, Program,
};
use std::io::Read;

pub(super) fn binary(path: &str, limit: usize) -> Check<Vec<u8>> {
    let file = std::fs::File::open(path).map_err(|e| format!("{path} — {e}"))?;
    let mut bytes = Vec::new();
    file.take(limit as u64 + 1)
        .read_to_end(&mut bytes)
        .map_err(|e| format!("{path} — {e}"))?;
    if bytes.len() > limit {
        return Err(format!("{path} exceeds {limit} bytes"));
    }
    Ok(bytes)
}

pub(super) fn compare(path: &str, script: &str) -> Check<()> {
    let text = String::from_utf8(binary(path, script.len() * 2)?)
        .map_err(|_| "certificate must be UTF-8")?;
    if text.replace("\r\n", "\n") != script {
        return Err(
            "certificate differs from the regenerated proof. No supplied proof text was run."
                .into(),
        );
    }
    Ok(())
}

pub(super) fn declarations(log: &str) -> Check<std::collections::BTreeSet<&str>> {
    let mut declarations = std::collections::BTreeSet::new();
    for line in log.lines() {
        let line = line.trim();
        if line.is_empty() {
            continue;
        }
        let (name, axioms) = if let Some(name) = line.strip_suffix(" does not depend on any axioms")
        {
            (name, None)
        } else if let Some((name, rest)) = line.split_once(" depends on axioms: [") {
            (
                name,
                Some(
                    rest.strip_suffix(']')
                        .ok_or("malformed Lean axiom report")?,
                ),
            )
        } else {
            return Err(format!("unexpected Lean diagnostic — {line}"));
        };
        if let Some(xs) = axioms {
            if xs
                .split(',')
                .any(|x| !matches!(x.trim(), "propext" | "Classical.choice" | "Quot.sound"))
            {
                return Err(format!("unexpected proof dependency — {line}"));
            }
        }
        declarations.insert(name.trim_matches('\''));
    }
    Ok(declarations)
}

fn check_origin(log: &str, full: bool) -> Check<()> {
    let checked = declarations(log)?;
    for name in [
        "Scan.layout",
        "Origin.expansion",
        "Origin.configuration",
        "Origin.cells",
        "Origin.budgets",
        "Origin.separate",
        "Origin.schedule",
    ] {
        if !checked.contains(name) {
            return Err(format!("missing checked Lean declaration {name}"));
        }
    }
    if full != checked.contains("Origin.from_source")
        || full != checked.contains("Origin.invariants")
        || full != checked.contains("Origin.sharing")
        || full != checked.contains("Origin.slots")
    {
        return Err("wrong source proof scope".into());
    }
    Ok(())
}

fn check_declarations(log: &str, b: &Bounds, clock: bool, quote: bool) -> Check<()> {
    let declarations = declarations(log)?;
    for key in [
        "Scan.shape",
        "Scan.layout",
        "Scan.bridge",
        "Scan.correct",
        "Instance.image_matches",
        "Instance.deadline",
        "Instance.ceiling",
        "Delivery.same_listing",
        "Delivery.verified",
        "Delivery.table",
        "Delivery.exact_bytes",
        "Delivery.parsed",
        "Delivery.counts",
        "Delivery.paired",
        "Delivery.limits",
        "Delivery.artifact",
        "Delivery.transfer",
        "Delivery.price",
        "Delivery.service",
        "Delivery.screen",
        "Delivery.head",
        "Delivery.reachable",
        "Delivery.reachable_limits",
    ] {
        if !declarations.contains(key) {
            return Err(format!("missing checked Lean declaration {key}"));
        }
    }
    let split = b.try_witness && b.reachable_begin + b.finish == b.paired;
    if b.try_witness != declarations.contains("Delivery.maximum")
        || split != declarations.contains("Delivery.simultaneous")
        || split != declarations.contains("Delivery.saturated")
        || quote != declarations.contains("Delivery.quote")
        || clock != declarations.contains("BlocksInstance.clock")
    {
        return Err("unexpected witness, price or clock certificate".into());
    }
    Ok(())
}

pub(super) fn expand(
    p: &Program,
    h: &Profile,
    source: &Unit,
    profile: &str,
    args: &[String],
) -> Check<String> {
    let script = source.proof(refine::expansion(p, h, source, profile)?, Claim::Expansion);
    match args {
        [] => (),
        [mode] if mode == "--lean" => return Ok(script),
        [mode, path] if mode == "--check" => compare(path, &script)?,
        _ => return Err(HELP.into()),
    }
    let log = checker("lean", &["--tstack=65536", "--stdin"], script)?;
    check_origin(&log, false)?;
    let project = source.validate(&log)?;
    Ok(format!("{project}Checked {} source and {} profile bytes · {} instructions · {} instances · {} task cells\nLean checked the expansion, state ownership and conditional schedule. Use attest for functional obligations and the direct file.\n{log}",source.len(),profile.len(),p.code.len(),p.instances.len(),p.states.len()))
}

pub(super) fn run(
    p: &Program,
    h: &Profile,
    args: &[String],
    texts: Option<(&Unit, &str)>,
) -> Check<String> {
    let file = &args[0];
    let bytes = binary(file, refine::MAX_BINARY)?;
    let proof = || match texts {
        Some((source, profile)) => Ok(source.proof(
            refine::attest(p, h, source, profile, &bytes)?,
            Claim::Delivered,
        )),
        None => refine::certificate(p, h, &bytes),
    };
    let supplied = match &args[1..] {
        [] => None,
        [mode] if mode == "--lean" => return proof(),
        [mode, path] if mode == "--check" => Some(path),
        _ => return Err(HELP.into()),
    };
    let expected = clockwing_lang::wasm(p, h)?;
    if bytes != expected {
        let at = bytes
            .iter()
            .zip(&expected)
            .position(|(a, b)| a != b)
            .unwrap_or(bytes.len().min(expected.len()));
        return Err(format!("direct WebAssembly differs from this task and profile at byte {at} (zero based). No certificate accepted."));
    }
    let script = proof()?;
    if let Some(path) = supplied {
        compare(path, &script)?;
    }
    validate(p, h, texts, &bytes, script, None)
}

fn validate(
    p: &Program,
    h: &Profile,
    texts: Option<(&Unit, &str)>,
    bytes: &[u8],
    script: String,
    save: Option<&str>,
) -> Check<String> {
    let bounds = Bounds::new(p, h)?;
    match texts {
        Some((source, _)) => source.feasible(p, save).map_err(|why| source.locate(why))?,
        None => super::feasible(p)?,
    }
    let log = checker("lean", &["--tstack=65536", "--stdin"], script)?;
    check_declarations(&log, &bounds, p.clock().is_some(), false)?;
    if let Some((source, profile)) = texts {
        check_origin(&log, true)?;
        let project = source.validate(&log)?;
        let scope = if p.functions.is_empty() {
            String::new()
        } else {
            format!("Entry {} and its calls. To verify all definitions and sizes, run 'clockwing verify FILE' without a host.\n",p.name)
        };
        return Ok(format!("{project}{scope}Checked {} source, {} profile and {} WebAssembly bytes · Z3 feasibility and Lean proof\nIndependent expansion, private state, conditional schedule and verified behavior in the closed Wasm model\n{}\n{}",source.len(),profile.len(),bytes.len(),bounds.summary(true),log));
    }
    Ok(format!("Checked {} bytes · Z3 feasibility and Lean proof\nIR contract, state and output ranges, arbitrary call histories, timing gates, fallback, encoding and decoding in the closed Wasm model\n{}\n{}",bytes.len(),bounds.summary(true),log))
}

pub(super) fn price(p: &Program, h: &Profile, args: &[String]) -> Check<String> {
    let words: Vec<_> = args.iter().map(String::as_str).collect();
    let (numbers, rest) = words.split_at(4);
    if matches!(rest, ["--verify" | "--lean"] | ["--check", _]) {
        let offer = refine::offer(numbers)?;
        let script = refine::quoted(p, h, offer)?;
        match rest {
            ["--lean"] => return Ok(script),
            ["--check", path] => compare(path, &script)?,
            _ => {}
        }
        let bounds = Bounds::new(p, h)?;
        feasible(p)?;
        let log = checker("lean", &["--tstack=65536", "--stdin"], script)?;
        check_declarations(&log, &bounds, p.clock().is_some(), true)?;
        let summary = offer.quote(p, h)?.summary();
        return Ok(format!("Checked the direct build, transfer costs and price ceiling with Z3 and Lean\n{summary}Conditional on the opcode price, stamp rules and other host work.\n{log}"));
    }
    refine::price(p, h, &words)
}

pub(super) fn refute(source: &Unit, case: &str, options: &[String]) -> Check<String> {
    let suite =
        String::from_utf8(binary(case, 65536)?).map_err(|_| "expected a UTF-8 test file")?;
    let (script, finding) =
        clockwing_lang::contract::refutation(source, &suite).map_err(|why| {
            if why.starts_with("test line ") {
                super::diagnostic::file(case, &suite, why)
            } else {
                source.locate(why)
            }
        })?;
    let script = source.proof(script, Claim::Refutation);
    match options {
        [] => (),
        [flag] if flag == "--lean" => return Ok(script),
        [flag, path] if flag == "--check" => compare(path, &script)?,
        _ => return Err(HELP.into()),
    }
    let log = checker("lean", &["--tstack=65536", "--stdin"], script)?;
    let checked = declarations(&log)?;
    for item in ["CaseProof.reproduced", "CaseProof.refuted"] {
        if !checked.contains(item) {
            return Err(format!("missing checked theorem {item}"));
        }
    }
    let project = source.validate(&log)?;
    let at = match source {
        Unit::Multiple(_, p) => p
            .location(finding.line)
            .map(|(name, _, row)| format!("{name}:{row}")),
        Unit::Single(..) => None,
    }
    .unwrap_or_else(|| format!("line {}", finding.line));
    Ok(format!(
        "{project}Lean confirmed a counterexample · {} · call {} · {at} · slot {}\n\
         CaseProof.reproduced · The earlier calls succeed from initialization. \
         The final call meets its preconditions and violates an obligation.\n\
         CaseProof.refuted · At least one function violates its specification. No host or timing claim.",
        finding.name, finding.calls, finding.slot
    ))
}

pub(super) fn functions(source: &Unit, options: &[String]) -> Check<String> {
    let (save, print, check) = match options {
        [] => (None, false, None),
        [flag] if flag == "--lean" => (None, true, None),
        [flag, path] if flag == "--check" => (None, false, Some(path)),
        [flag, path] if flag == "--save-case" => {
            (Some(super::units::case_path(path)?), false, None)
        }
        _ => return Err(HELP.into()),
    };
    let (script, summary) = clockwing_lang::contract::library(
        source,
        |q| checker("z3", &["-T:20", "-in"], q),
        |p| source.feasible(p, save),
    )
    .map_err(|why| source.locate(why))?;
    let script = source.proof(script, Claim::Library);
    if print {
        return Ok(script);
    }
    if let Some(path) = check {
        compare(path, &script)?;
    }
    let log = checker("lean", &["--tstack=65536", "--stdin"], script)?;
    let checked = declarations(&log)?;
    for item in [
        "LibraryProof.expanded",
        "LibraryProof.verified",
        "LibraryProof.retained",
        "LibraryProof.invariants",
        "LibraryProof.sharing",
        "LibraryProof.slots",
    ] {
        if !checked.contains(item) {
            return Err(format!("missing checked theorem {item}"));
        }
    }
    let project = source.validate(&log)?;
    Ok(format!("{summary}{project}Lean checked all function bodies against the source, including every declared size, initial feasibility, range safety and contracts.\nTheorem LibraryProof.verified · no host or timing claim."))
}

pub(super) fn compiled(
    p: &Program,
    source: &Unit,
    profile: &str,
    options: &[String],
) -> Check<String> {
    let (dir, save) = match options {
        [] => (None, None),
        [flag, path] if flag == "--emit" => (Some(std::path::Path::new(path)), None),
        [flag, path] if flag == "--save-case" && !p.functions.is_empty() => {
            (None, Some(super::units::case_path(path)?))
        }
        _ => return Err(HELP.into()),
    };
    let h = Profile::parse(profile)?;
    let report = super::admission(p, &h)?;
    let bytes = clockwing_lang::wasm(p, &h)?;
    let script = source.proof(
        refine::attest(p, &h, source, profile, &bytes)?,
        Claim::Delivered,
    );
    let text = validate(p, &h, Some((source, profile)), &bytes, script.clone(), save)?;
    let mut result = format!("{report}{text}");
    if let Some(dir) = dir {
        use super::deployment::put;
        std::fs::create_dir(dir)
            .map_err(|why| format!("expected a new directory at {}: {why}", dir.display()))?;
        for (name, data) in [
            ("program.cw", source.as_bytes()),
            ("profile.host", profile.as_bytes()),
            ("program.wasm", &bytes),
            ("Origin.lean", script.as_bytes()),
            ("report.txt", result.as_bytes()),
        ] {
            put(dir, name, data)?;
        }
        source.export(dir)?;
        result.push_str(&format!(
            "\nWrote source, host assumptions, guest, proof and report to {}.",
            dir.display()
        ));
    }
    Ok(result)
}
