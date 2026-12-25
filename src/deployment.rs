//! Host-side system commands. A manifest and its paths must come from
//! the project being built. Never execute proof text from a bundle.
use super::{checker, delivery, feasible_at, HELP};
use clockwing_lang::{
    refine::MAX_BINARY,
    system::{Job, Manifest, System},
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
struct Bundle<'a> {
    jobs: &'a [Job],
    proof: String,
    report: String,
    mode: &'a str,
    miss: bool,
}
impl Bundle<'_> {
    fn names(&self) -> (&'static str, &'static str) {
        if self.miss {
            ("miss.txt", "Miss.lean")
        } else {
            ("schedule.txt", "System.lean")
        }
    }

    fn emit(&self, path: &str) -> Check<String> {
        let dir = Path::new(path);
        fs::create_dir(dir).map_err(|e| format!("expected a new directory at {path}: {e}"))?;
        let (report, proof) = self.names();
        put(dir, report, self.report.as_bytes())?;
        for (i, j) in self.jobs.iter().enumerate() {
            put(dir, &format!("task-{i}.wasm"), &j.guest)?;
        }
        put(dir, proof, self.proof.as_bytes())?;
        Ok(format!(
            "Generated {} files in {path}. Run {} with --check {path} to verify.",
            self.jobs.len() + 2,
            if self.miss {
                "the same mixed --witness command"
            } else {
                self.mode
            }
        ))
    }

    fn compare(&self, path: &str) -> Check<()> {
        let dir = Path::new(path);
        for (i, j) in self.jobs.iter().enumerate() {
            let name = dir.join(format!("task-{i}.wasm"));
            let bytes = delivery::binary(name.to_str().ok_or("bad guest path")?, MAX_BINARY)?;
            if bytes != j.guest {
                return Err(format!("task-{i}.wasm differs from the direct build"));
            }
        }
        let (report, proof) = self.names();
        if text(&dir.join(report), 65536)?.replace("\r\n", "\n") != self.report {
            return Err(format!("{report} differs from the calculated schedule"));
        }
        delivery::compare(
            dir.join(proof).to_str().ok_or("bad proof path")?,
            &self.proof,
        )
    }

    fn check(self, options: &[String]) -> Check<String> {
        match options {
            [op] if op == "--lean" => return Ok(self.proof),
            [op, dir] if op == "--emit" => return self.emit(dir),
            [op, dir] if op == "--check" => self.compare(dir)?,
            [op] if op == "--verify" => (),
            _ => return Err(HELP.into()),
        }
        for job in self.jobs {
            feasible_at(&job.program, Some(&job.source))
                .map_err(|e| format!("{}: {e}", job.program.name))?;
        }
        let log = checker("lean", &["--tstack=65536", "--stdin"], self.proof)?;
        let names = delivery::declarations(&log)?;
        let (layout, claim) = if self.miss {
            ("Deployment.indexed", "Deployment.refuted")
        } else if self.mode == "system" {
            ("Deployment.no_overlap", "Deployment.deadlines")
        } else {
            ("Deployment.fifo", "Deployment.deadlines")
        };
        for item in ["Deployment.parsed", layout, claim] {
            if !names.contains(item) {
                return Err(format!("missing checked theorem {item}"));
            }
        }
        for i in 0..self.jobs.len() {
            for name in [
                format!("Job{i}.Origin.from_source"),
                format!("Job{i}.Origin.invariants"),
                format!("Job{i}.Origin.sharing"),
                format!("Job{i}.Origin.slots"),
                format!("Deployment.ready{i}"),
            ] {
                if !names.contains(name.as_str()) {
                    return Err(format!("missing checked theorem {name}"));
                }
            }
        }
        let schedule=match self.mode {
            "mixed" if self.miss=>"a complete legal prefix that misses a deadline even with zero service time",
            "mixed"=>"mixed FIFO capacity and deadlines for every legal periodic and sporadic release order",
            "events"=>"FIFO capacity and deadlines for every legal arrival sequence",
            _=>"all release pairs"
        };
        Ok(format!("{}\nZ3 confirmed all entry domains and functional obligations.\nLean checked the manifest, source, hosts, exact guests, processor supply obligations and {schedule}.\nTheorem {claim} · conditional on the target and dispatch model.", self.report))
    }
}

pub(super) fn run(args: &[String], mode: &str) -> Check<String> {
    let (path, options) = args.split_first().ok_or(HELP)?;
    let path = Path::new(path);
    let dir = path.parent().ok_or("expected system file")?;
    let raw = text(path, 16384)?;
    let events = mode != "system";
    let manifest = match mode {
        "mixed" => Manifest::mixed(raw)?,
        "events" => Manifest::events(raw)?,
        "system" => Manifest::parse(raw)?,
        _ => return Err(HELP.into()),
    };
    let read = |p: &str| text(&dir.join(p), if p.ends_with(".cw") { 65536 } else { 16384 });
    if let [op, trace, rest @ ..] = options {
        if mode == "mixed" && op == "--witness" {
            let missed = System::witness(manifest, read, &text(Path::new(trace), 16384)?)?;
            if rest.is_empty() {
                return Ok(missed.report().to_owned());
            }
            return Bundle {
                jobs: missed.jobs(),
                proof: missed.certificate()?,
                report: missed.report().into(),
                mode,
                miss: true,
            }
            .check(rest);
        }
    }
    let system = System::build(manifest, read)?;
    if options.is_empty() {
        return Ok(system.report());
    }
    if let [op, trace] = options {
        if events && op == "--simulate" {
            return system.simulate(&text(Path::new(trace), 1_048_576)?);
        }
    }
    Bundle {
        jobs: &system.jobs,
        proof: system.certificate()?,
        report: system.report(),
        mode,
        miss: false,
    }
    .check(options)
}
