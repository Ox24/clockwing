use clockwing_lang::{analyze, prove, replay, rust, Check, Profile};
use std::io::{IsTerminal, Write};
use std::process::{Command, Stdio};
use std::{env, fs, process::ExitCode};
mod contracts;
mod delivery;
mod deployment;
mod diagnostic;
mod group_cli;
mod route_cli;
mod units;

const HELP: &str = concat!(
    "Clockwing ",
    env!("CARGO_PKG_VERSION"),
    "   times in microseconds
  clockwing new NEW_DIR
  clockwing fmt FILE [--check | --out NEW_FILE]
  clockwing link PROJECT.cwp NEW_FILE.cw
  clockwing eval FILE 'function(args)' [...]
  clockwing trace FILE [--frames] 'function(args)' [...]
  clockwing simulate FILE HOST FILE.cwr [--frames]
  clockwing inspect FILE [--rows]
  clockwing explore FILE [FUNCTION] [--save-case NEW.cwt]
  clockwing test FILE TESTS.cwt
  clockwing refute FILE CASE.cwt [--lean | --check Case.lean]
  clockwing check FILE [HOST]
  clockwing guard TASK HOST [--rtl | --lean | --verify | --replay TRACE]
  clockwing guard TASK HOST --limits MAX_OFFER_GAP MAX_HELD_AGE
  clockwing verify FILE [--lean | --check Library.lean | --save-case NEW.cwt]
  clockwing verify FILE --with FILE [--with FILE ...] [--fresh] [--plan | --lean | --check Group.lean]
  clockwing verify FILE HOST [--emit NEW_DIR | --save-case NEW.cwt]   (requires lean and z3 on PATH)
  clockwing audit TASK HOST OBSERVATIONS.csv
  clockwing schedule TASK HOST [TASK HOST ...]
  clockwing mixed FILE.cws [--simulate TRACE | --verify | --lean | --emit NEW_DIR | --check DIR]
  clockwing mixed FILE.cws --witness TRACE [--verify | --lean | --emit NEW_DIR | --check DIR]
  clockwing events FILE.cws [--simulate TRACE | --verify | --lean | --emit NEW_DIR | --check DIR]
  clockwing system FILE.cws [--verify | --lean | --emit NEW_DIR | --check DIR]
  clockwing route ROUTE [--verify | --check Route.lean | --lean | --sweep | --replay TRACE | --lineage TRACE]
  clockwing place TASK HOST [FIXED_TASK FIXED_HOST ...]
  clockwing prove TASK [maximum transitions, default 100000]
  clockwing contract FILE --call 'function(args)' --candidate VALUE
  clockwing contract TASK --case VALUES [--candidate VALUES]
  clockwing contract TASK [--state] [--packed] [--finite | --smt | --verify | --lean | --check FILE]
  clockwing contract TASK [--state] [--packed] --require-unique
  clockwing run TASK HOST TRACE
  clockwing bus TASK HOST CAPTURE.bus
  clockwing domain TASK HOST LAYOUT [--rust | --lean | --verify | --replay LOG | --audit LOG]
  clockwing ir TASK [--slots]
  clockwing smt TASK > obligations.smt2
  clockwing vc TASK > Scan.lean
  clockwing lean TASK HOST > Instance.lean
  clockwing wasm TASK HOST [new-file.wasm]
  clockwing expand TASK HOST [--lean | --check Expansion.lean]
  clockwing attest TASK HOST file.wasm [--lean | --check Origin.lean]
  clockwing refine TASK HOST file.wasm [--lean | --check Delivery.lean]
  clockwing price TASK HOST PUTS GETS BEFORE_NS AFTER_NS [NS_PER_OPCODE | --verify | --lean | --check Quote.lean]
  clockwing build TASK HOST > controller.rs"
);

fn read(path: &str) -> Check<String> {
    fs::read_to_string(path).map_err(|e| format!("{path} — {e}"))
}
fn checker(tool: &str, args: &[&str], input: String) -> Check<String> {
    let mut child = Command::new(tool)
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("could not start {tool} on PATH — {e}"))?;
    let mut stdin = child.stdin.take().unwrap();
    // Drain both output pipes while sending a potentially large proof.
    let sender = std::thread::spawn(move || stdin.write_all(input.as_bytes()));
    let out = child
        .wait_with_output()
        .map_err(|e| format!("{tool} failed — {e}"))?;
    let sent = sender
        .join()
        .map_err(|_| format!("failed to send {tool} input"))?;
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    if sent.is_err()
        || !out.status.success()
        || [stdout.as_ref(), stderr.as_ref()].iter().any(|s| {
            s.contains("sorryAx") || s.contains("declaration uses 'sorry'") || s.contains("error:")
        })
    {
        return Err(format!(
            "{tool} did not verify this obligation\n{stdout}{stderr}"
        ));
    }
    Ok(stdout.into_owned())
}

fn host_file(path: &str) -> Check<Profile> {
    let text = read(path)?;
    Profile::parse(&text).map_err(|why| diagnostic::file(path, &text, why))
}

fn feasible(p: &clockwing_lang::Program) -> Check<()> {
    feasible_at(p, None)
}
fn feasible_at(p: &clockwing_lang::Program, source: Option<&str>) -> Check<()> {
    feasible_with(p, source, |v| v.describe(None))
}
fn feasible_with(
    p: &clockwing_lang::Program,
    source: Option<&str>,
    report: impl FnOnce(clockwing_lang::contract::Violation<'_>) -> String,
) -> Check<()> {
    let smt = checker("z3", &["-T:20", "-in"], clockwing_lang::smt(p))?;
    match smt.split_whitespace().collect::<Vec<_>>().as_slice() {
        ["sat", "unsat"] => (),
        ["unsat", _] => return Err("empty precondition domain at initialization".into()),
        ["sat", "sat"] => {
            return Err(clockwing_lang::contract::counterexample_with(
                p,
                source,
                |q| checker("z3", &["-T:20", "-in"], q),
                report,
            )?);
        }
        _ => return Err(format!("inconclusive solver response — {smt}")),
    }
    Ok(())
}

// Both check and verify report the numeric bound, budget, remaining
// margin and all failed conditions before any proof request or file write.
fn admission(p: &clockwing_lang::Program, h: &Profile) -> Check<String> {
    let report = analyze(p, h);
    let text = report.display(p, h);
    if report.errors.is_empty() {
        Ok(text)
    } else {
        Err(text)
    }
}

fn verify(p: &clockwing_lang::Program, h: &Profile) -> Check<String> {
    let report = admission(p, h)?;
    feasible(p)?;
    let scan = checker("lean", &["--stdin"], clockwing_lang::vc(p))?;
    let timing = checker("lean", &["--stdin"], clockwing_lang::lean(p, h)?)?;
    if !scan.contains("Scan.correct")
        || !scan.contains("Scan.bridge")
        || !scan.contains("Scan.layout")
        || !timing.contains("Instance.layout")
        || !timing.contains("Instance.image_matches")
        || !timing.contains("Instance.ceiling")
        || !timing.contains("Instance.deadline")
        || (p.clock().is_some()
            && (!timing.contains("BlocksInstance.clock")
                || timing.matches("'BlocksInstance.transfer").count() != p.block_count()))
        || !timing.contains(if h.links.is_empty() {
            "Instance.fresh"
        } else {
            "Instance.frontier"
        })
    {
        return Err("missing expected Lean declarations".into());
    }
    Ok(format!("{}Z3 · feasible initialization, no one-step violation\nLean · layout, executable image, functional and timing obligations checked\nThese results depend on the IR translation and supplied host bounds.\n{scan}{timing}",report))
}
fn run(a: &[String]) -> Check<String> {
    if a.is_empty() || a == ["--help"] || a == ["-h"] {
        return Ok(HELP.into());
    }
    if a == ["--version"] {
        return Ok(env!("CARGO_PKG_VERSION").into());
    }
    if a.len() < 2 {
        return Err(HELP.into());
    }
    if a[0] == "verify" && a.get(2).is_some_and(|s| s == "--with") {
        return group_cli::run(&a[1..]);
    }
    if a[0] == "verify"
        && a.get(2)
            .is_some_and(|s| matches!(s.as_str(), "--plan" | "--fresh"))
    {
        return Err("group verification needs a second document — use 'verify FILE --with FILE' before --plan or --fresh".into());
    }
    if a[0] == "new" {
        if a.len() != 2 {
            return Err(HELP.into());
        }
        return units::new_project(&a[1]);
    }
    if a[0] == "link" {
        if a.len() != 3 {
            return Err(HELP.into());
        }
        return units::link(&a[1], &a[2]);
    }
    if a[0] == "refute" && a.len() >= 3 {
        return delivery::refute(&units::read(&a[1])?, &a[2], &a[3..]);
    }
    if a[0] == "test" {
        if a.len() != 3 {
            return Err(HELP.into());
        }
        let src = units::read(&a[1])?;
        let tests = read(&a[2])?;
        return clockwing_lang::test_program(&src, &tests).map_err(|why| {
            if why.starts_with("test line ")
                || why
                    .strip_prefix("test ")
                    .is_some_and(|s| s.contains(" · line "))
            {
                diagnostic::file(&a[2], &tests, why)
            } else {
                src.locate(why)
            }
        });
    }
    if a[0] == "simulate" {
        if a.len() != 4 && !(a.len() == 5 && a[4] == "--frames") {
            return Err(HELP.into());
        }
        let src = units::read(&a[1])?;
        let host = host_file(&a[2])?;
        let script = read(&a[3])?;
        let simulation = clockwing_lang::simulate(&src, &host, &script).map_err(|why| {
            if why.starts_with("simulation line ") {
                diagnostic::file(&a[3], &script, why)
            } else {
                src.locate(why)
            }
        })?;
        return Ok(if a.len() == 5 {
            simulation.frames
        } else {
            simulation.summary
        });
    }
    if a[0] == "inspect" {
        if a.len() > 3 || a.get(2).is_some_and(|s| s != "--rows") {
            return Err(HELP.into());
        }
        let rows = a.len() == 3;
        let src = units::read(&a[1])?;
        return match &src {
            units::Unit::Multiple(_, project) => project.inspect(rows),
            units::Unit::Single(_, source) => {
                clockwing_lang::inspect(source, rows).map_err(|why| src.locate(why))
            }
        };
    }
    if a[0] == "trace" {
        let frames = a.get(2).is_some_and(|s| s == "--frames");
        let src = units::read(&a[1])?;
        let calls = &a[2 + usize::from(frames)..];
        return match &src {
            units::Unit::Multiple(_, project) => project.trace_calls(calls, frames),
            units::Unit::Single(_, source) => {
                clockwing_lang::trace_calls(source, calls, frames).map_err(|why| src.locate(why))
            }
        };
    }
    if a[0] == "eval" {
        let src = units::read(&a[1])?;
        return clockwing_lang::evaluate(&src, &a[2..]).map_err(|why| src.locate(why));
    }
    if matches!(a[0].as_str(), "system" | "events" | "mixed") {
        return deployment::run(&a[1..], &a[0]);
    }
    if a[0] == "route" {
        return route_cli::run(&a[1..]);
    }
    if matches!(a[0].as_str(), "schedule" | "place") {
        if a.len().is_multiple_of(2) || a.len() > 257 {
            return Err(HELP.into());
        }
        let pairs = a[1..]
            .chunks_exact(2)
            .map(|pair| Ok((units::read(&pair[0])?.compile()?, host_file(&pair[1])?)))
            .collect::<Check<Vec<_>>>()?;
        if a[0] == "place" {
            let fit = clockwing_lang::place(&pairs)?;
            return Ok(format!("{} · first phase {} us\nTiming ceiling {} instructions at phase {} us with fixed peers",pairs[0].0.name,fit.phase,fit.ceiling,fit.phase_at_ceiling));
        }
        return clockwing_lang::schedule(&pairs);
    }
    let source = units::read(&a[1])?;
    if a[0] == "contract" && a.len() == 6 && a[2] == "--call" && a[4] == "--candidate" {
        return clockwing_lang::compare_return(&source, &a[3], &a[5])
            .map_err(|why| source.locate(why));
    }
    if a[0] == "explore" {
        let (name, save) = match &a[2..] {
            [] => ("", None),
            [name] if !name.starts_with('-') => (name.as_str(), None),
            [flag, path] if flag == "--save-case" => ("", Some(units::case_path(path)?)),
            [name, flag, path] if flag == "--save-case" && !name.starts_with('-') => {
                (name.as_str(), Some(units::case_path(path)?))
            }
            _ => return Err(HELP.into()),
        };
        return clockwing_lang::contract::examine_with(
            &source,
            name,
            clockwing_lang::contract::MAX_CASES,
            |v| source.violation(v, save),
        )
        .map_err(|why| source.locate(why));
    }
    if a[0] == "check" && a.len() == 2 {
        return clockwing_lang::check_definitions(&source).map_err(|why| source.locate(why));
    }
    if a[0] == "verify"
        && (a.len() == 2 || matches!(a[2].as_str(), "--lean" | "--check" | "--save-case"))
    {
        return delivery::functions(&source, &a[2..]);
    }
    let p = source.compile()?;
    let host = || host_file(&a[2]);
    match (a[0].as_str(), a.len()) {
        ("contract", _) => contracts::run(&p, &source, &a[2..]),
        ("verify", 3) if p.functions.is_empty() => verify(&p, &host()?),
        ("verify", 3 | 5) => {
            let profile = read(&a[2])?;
            delivery::compiled(&p, &source, &profile, &a[3..])
        }
        ("expand", 3..=5) | ("attest", 4..=6) => {
            let profile = read(&a[2])?;
            let h = Profile::parse(&profile)?;
            if a[0] == "expand" {
                delivery::expand(&p, &h, &source, &profile, &a[3..])
            } else {
                delivery::run(&p, &h, &a[3..], Some((&source, &profile)))
            }
        }
        ("refine", 4..=6) => delivery::run(&p, &host()?, &a[3..], None),
        ("price", 7..=9) => delivery::price(&p, &host()?, &a[3..]),
        ("domain", 4..=6) => {
            let h = host()?;
            let layout = clockwing_lang::domain::Domain::parse(&p, &h, &read(&a[3])?)?;
            match &a[4..] {
                [] => layout.describe(),
                [mode, log] if matches!(mode.as_str(), "--replay" | "--audit") => {
                    layout.replay(&read(log)?, mode == "--audit")
                }
                [mode] if mode == "--rust" => layout.rust(),
                [mode] if mode == "--lean" => layout.lean(),
                [mode] if mode == "--verify" => {
                    layout.describe()?;
                    verify(&p, &h)?;
                    let certificate = checker("lean", &["--stdin"], layout.lean()?)?;
                    for name in clockwing_lang::domain::OBLIGATIONS {
                        if !certificate.contains(&format!("'Device.{name}' ")) {
                            return Err(format!("missing device certificate declaration {name}"));
                        }
                    }
                    Ok(format!("{}Z3 and Lean · scan, mapping, transfer and latch obligations checked\nDriver, time bounds and physical endpoint require external evidence.\n{}",layout.describe()?,certificate))
                }
                _ => Err(HELP.into()),
            }
        }
        ("guard", 3..=6) => {
            let h = host()?;
            let g = clockwing_lang::guard::Guard::new(&p, &h)?;
            match &a[3..] {
                [] => Ok(g.describe()),
                [mode] if mode == "--rtl" => Ok(g.rtl()),
                [mode] if mode == "--lean" => clockwing_lang::guard::lean(&p, &h),
                [mode, gap, age] if mode == "--limits" => g.limits_from(gap, age),
                [mode] if mode == "--verify" => {
                    verify(&p, &h)?;
                    let result =
                        checker("lean", &["--stdin"], clockwing_lang::guard::lean(&p, &h)?)?;
                    for theorem in [
                        "GuardInstance.schedule",
                        "GuardInstance.fits",
                        "GuardInstance.handoff",
                        "GuardInstance.absent",
                        "GuardInstance.final_offer",
                        "GuardInstance.gaps",
                        "GuardInstance.held",
                        "GuardInstance.policy",
                    ] {
                        if !result.contains(theorem) {
                            return Err("missing guard certificate declaration".into());
                        }
                    }
                    Ok(format!("{}\nZ3 and Lean · scan, clock, handoff and missing-result obligations checked\nCheck the actual RTL separately with validation/guard.py.\n{}",g.describe(),result))
                }
                [mode, path] if mode == "--replay" => g.replay(&read(path)?),
                _ => Err(HELP.into()),
            }
        }
        ("check", 3) => admission(&p, &host()?),
        ("prove", 2 | 3) => {
            let limit = if a.len() == 3 {
                a[2].parse().map_err(|_| "invalid transition limit")?
            } else {
                100_000
            };
            let c = prove(&p, limit)?;
            Ok(format!(
                "EXHAUSTIVE · {} reachable states · {} transitions · {} rejected by preconditions",
                c.states, c.transitions, c.refused
            ))
        }
        ("ir", 2) => Ok(p.listing()),
        ("ir", 3) if a[2] == "--slots" => Ok(p.slots()),
        ("run", 4) => replay(&p, &host()?, &read(&a[3])?),
        ("bus", 4) => clockwing_lang::bus(&p, &host()?, &read(&a[3])?),
        ("audit", 4) => clockwing_lang::audit(&p, &host()?, &read(&a[3])?),
        ("build", 3) => rust(&p, &host()?),
        ("smt", 2) => Ok(clockwing_lang::smt(&p)),
        ("vc", 2) => Ok(clockwing_lang::vc(&p)),
        ("lean", 3) => clockwing_lang::lean(&p, &host()?),
        _ => Err(HELP.into()),
    }
}

fn emit_wasm(a: &[String]) -> Check<()> {
    if !matches!(a.len(), 3 | 4) {
        return Err(HELP.into());
    }
    let task = units::read(&a[1])?.compile()?;
    let profile = host_file(&a[2])?;
    let bytes = clockwing_lang::wasm(&task, &profile)?;
    if let Some(path) = a.get(3) {
        let mut file = fs::OpenOptions::new()
            .create_new(true)
            .write(true)
            .open(path)
            .map_err(|e| format!("cannot create {path} — {e}"))?;
        file.write_all(&bytes)
            .map_err(|e| format!("cannot write {path} — {e}"))?;
        println!("{} bytes written to {path}", bytes.len());
        Ok(())
    } else if std::io::stdout().is_terminal() {
        Err("specify a new .wasm file or pipe binary output".into())
    } else {
        std::io::stdout()
            .lock()
            .write_all(&bytes)
            .map_err(|e| e.to_string())
    }
}

fn main() -> ExitCode {
    let args = env::args().skip(1).collect::<Vec<_>>();
    if let Some(command @ ("wasm" | "fmt")) = args.first().map(String::as_str) {
        let written = if command == "fmt" {
            units::format_file(&args[1..])
        } else {
            emit_wasm(&args)
        };
        return match written {
            Ok(()) => ExitCode::SUCCESS,
            Err(message) => {
                eprintln!("{message}");
                ExitCode::FAILURE
            }
        };
    }
    match run(&args) {
        Ok(s) => {
            println!("{}", s.trim_end());
            ExitCode::SUCCESS
        }
        Err(e) => {
            eprintln!("{}", e.trim_end());
            ExitCode::FAILURE
        }
    }
}
