//! Verify an external file without executing any controller or proof text
//! supplied by the caller. Only a regenerated Lean script goes to stdin.
use super::{checker, feasible, HELP};
use clockwing_lang::{
    refine::{self, Bounds},
    Check, Profile, Program,
};
use std::io::Read;

fn binary(path: &str, limit: usize) -> Check<Vec<u8>> {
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

fn compare(path: &str, script: &str) -> Check<()> {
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

fn check_declarations(log: &str, b: &Bounds, clock: bool, quote: bool) -> Check<()> {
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

pub(super) fn run(p: &Program, h: &Profile, args: &[String]) -> Check<String> {
    let file = &args[0];
    let bytes = binary(file, refine::MAX_BINARY)?;
    let supplied = match &args[1..] {
        [] => None,
        [mode] if mode == "--lean" => return refine::certificate(p, h, &bytes),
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
    let script = refine::certificate(p, h, &bytes)?;
    if let Some(path) = supplied {
        compare(path, &script)?;
    }
    let bounds = Bounds::new(p, h)?;
    feasible(p)?;
    let log = checker("lean", &["--tstack=65536", "--stdin"], script)?;
    check_declarations(&log, &bounds, p.clock().is_some(), false)?;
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
