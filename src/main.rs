use clockwing_lang::{analyze, compile, prove, replay, rust, Check, Profile};
use std::{env, fs, process::ExitCode};
const HELP: &str = "Clockwing 0.1.0   times in microseconds
  clockwing check TASK HOST
  clockwing audit TASK HOST OBSERVATIONS.csv
  clockwing schedule TASK HOST [TASK HOST ...]
  clockwing prove TASK [maximum transitions, default 100000]
  clockwing run TASK HOST TRACE
  clockwing ir TASK
  clockwing smt TASK > obligations.smt2
  clockwing vc TASK > Scan.lean
  clockwing lean TASK HOST > Instance.lean
  clockwing build TASK HOST > controller.rs";

fn read(path: &str) -> Check<String> {
    fs::read_to_string(path).map_err(|e| format!("{path} — {e}"))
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
    if a[0] == "schedule" {
        if a.len().is_multiple_of(2) || a.len() > 257 {
            return Err(HELP.into());
        }
        let pairs = a[1..]
            .chunks_exact(2)
            .map(|pair| {
                Ok((
                    compile(&read(&pair[0])?)?,
                    Profile::parse(&read(&pair[1])?)?,
                ))
            })
            .collect::<Check<Vec<_>>>()?;
        return clockwing_lang::schedule(&pairs);
    }
    let p = compile(&read(&a[1])?)?;
    let host = || Profile::parse(&read(&a[2])?);
    match (a[0].as_str(), a.len()) {
        ("check", 3) => {
            let h = host()?;
            let r = analyze(&p, &h);
            let s = r.display(&p, &h);
            if r.errors.is_empty() {
                Ok(s)
            } else {
                Err(s)
            }
        }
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
        ("ir", 2) => Ok(p
            .code
            .iter()
            .zip(&p.lines)
            .enumerate()
            .map(|(i, (op, l))| format!("{i:3}  line {l:3}  {op:?}\n"))
            .collect()),
        ("run", 4) => replay(&p, &host()?, &read(&a[3])?),
        ("audit", 4) => clockwing_lang::audit(&p, &host()?, &read(&a[3])?),
        ("build", 3) => rust(&p, &host()?),
        ("smt", 2) => Ok(clockwing_lang::smt(&p)),
        ("vc", 2) => Ok(clockwing_lang::vc(&p)),
        ("lean", 3) => clockwing_lang::lean(&p, &host()?),
        _ => Err(HELP.into()),
    }
}

fn main() -> ExitCode {
    match run(&env::args().skip(1).collect::<Vec<_>>()) {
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
