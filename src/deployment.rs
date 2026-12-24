//! Host-side system commands. A manifest and its paths must come from
//! the project being built. Never execute proof text from a bundle.
use super::{checker, delivery, feasible_at, HELP};
use clockwing_lang::{
    refine::MAX_BINARY,
    system::{Manifest, System},
    Check,
};
use std::fs;
use std::io::Write;
use std::path::Path;

fn text(path: &Path, limit: usize) -> Check<String> {
    let s = path.to_str().ok_or("expected a UTF-8 path")?;
    String::from_utf8(delivery::binary(s, limit)?).map_err(|_| format!("{s}: expected UTF-8"))
}
pub(super) fn put(dir: &Path, name: &str, data: &[u8]) -> Check<()> {
    let path = dir.join(name);
    let mut f = fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&path)
        .map_err(|e| format!("{}: {e}", path.display()))?;
    f.write_all(data)
        .map_err(|e| format!("{}: {e}", path.display()))
}
fn emit(system: &System, path: &str, proof: &str) -> Check<String> {
    let dir = Path::new(path);
    fs::create_dir(dir).map_err(|e| format!("expected a new directory at {path}: {e}"))?;
    put(dir, "schedule.txt", system.report().as_bytes())?;
    for (i, j) in system.jobs.iter().enumerate() {
        put(dir, &format!("task-{i}.wasm"), &j.guest)?
    }
    put(dir, "System.lean", proof.as_bytes())?;
    Ok(format!(
        "Generated {} files in {path}. Run {} with --check {path} to verify.",
        system.jobs.len() + 2,
        if system.manifest.setup().is_some() {
            "events"
        } else {
            "system"
        }
    ))
}
fn compare(system: &System, path: &str, proof: &str) -> Check<()> {
    let dir = Path::new(path);
    for (i, j) in system.jobs.iter().enumerate() {
        let name = dir.join(format!("task-{i}.wasm"));
        let bytes = delivery::binary(name.to_str().ok_or("bad guest path")?, MAX_BINARY)?;
        if bytes != j.guest {
            return Err(format!("task-{i}.wasm differs from the direct build"));
        }
    }
    let report = dir.join("schedule.txt");
    if text(&report, 65536)?.replace("\r\n", "\n") != system.report() {
        return Err("schedule.txt differs from the calculated schedule".into());
    }
    delivery::compare(
        dir.join("System.lean").to_str().ok_or("bad proof path")?,
        proof,
    )
}

pub(super) fn run(args: &[String], events: bool) -> Check<String> {
    let (path, options) = args.split_first().ok_or(HELP)?;
    let path = Path::new(path);
    let dir = path.parent().ok_or("expected system file")?;
    let raw = text(path, 16384)?;
    let manifest = if events {
        Manifest::events(raw)?
    } else {
        Manifest::parse(raw)?
    };
    let system = System::build(manifest, |p| {
        text(&dir.join(p), if p.ends_with(".cw") { 65536 } else { 16384 })
    })?;
    if options.is_empty() {
        return Ok(system.report());
    }
    if let [op, trace] = options {
        if events && op == "--simulate" {
            return system.simulate(&text(Path::new(trace), 1_048_576)?);
        }
    }
    let proof = system.certificate()?;
    match options {
        [op] if op == "--lean" => return Ok(proof),
        [op, dir] if op == "--emit" => return emit(&system, dir, &proof),
        [op, dir] if op == "--check" => compare(&system, dir, &proof)?,
        [op] if op == "--verify" => (),
        _ => return Err(HELP.into()),
    }
    for job in &system.jobs {
        feasible_at(&job.program, Some(&job.source))
            .map_err(|e| format!("{}: {e}", job.program.name))?;
    }
    let log = checker("lean", &["--tstack=65536", "--stdin"], proof)?;
    let names = delivery::declarations(&log)?;
    for item in [
        "Deployment.parsed",
        if events {
            "Deployment.fifo"
        } else {
            "Deployment.no_overlap"
        },
        "Deployment.deadlines",
    ] {
        if !names.contains(item) {
            return Err(format!("missing checked theorem {item}"));
        }
    }
    for i in 0..system.jobs.len() {
        for name in [
            format!("Job{i}.Origin.from_source"),
            format!("Deployment.ready{i}"),
        ] {
            if !names.contains(name.as_str()) {
                return Err(format!("missing checked theorem {name}"));
            }
        }
    }
    let schedule = if events {
        "FIFO capacity and deadlines for every legal arrival sequence"
    } else {
        "all release pairs"
    };
    Ok(format!("{}\nZ3 confirmed all entry domains and functional obligations.\nLean checked the manifest, source, hosts, exact guests, processor supply obligations and {schedule}.\nTheorem Deployment.deadlines · conditional on the target and dispatch model.",system.report()))
}
