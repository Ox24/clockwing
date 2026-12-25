//! Offline development API. This allocating module is separate from target Wasm.
use crate::*;
use std::cell::RefCell;

#[derive(Default)]
struct Buffers {
    input: Vec<u8>,
    out: String,
    metrics: Vec<i64>,
}
thread_local! {static SESSION:RefCell<Buffers>=RefCell::new(Buffers::default());}

#[no_mangle]
pub extern "C" fn reserve(bytes: u32) -> *mut u8 {
    SESSION.with_borrow_mut(|b| {
        if bytes > 256 * 1024 {
            return std::ptr::null_mut();
        }
        b.input.resize(bytes as usize, 0);
        b.input.as_mut_ptr()
    })
}

// A closed in-memory project. Only entries explicitly supplied by the
// editor are available. Nothing is resolved against a filesystem or URL.
fn project(mode: u32, text: &str) -> Check<String> {
    use crate::system::{Manifest, System};
    use std::{collections::BTreeMap, fmt::Write};
    let mut parts = text.split('\0');
    let raw = parts.next().unwrap_or("").into();
    let manifest = if mode >= 51 {
        Manifest::mixed(raw)?
    } else if mode >= 33 {
        Manifest::events(raw)?
    } else {
        Manifest::parse(raw)?
    };
    let arrivals = if matches!(mode, 35 | 53..=55) {
        parts.next()
    } else {
        None
    };
    let mut files = BTreeMap::new();
    while let Some(name) = parts.next() {
        let data = parts.next().ok_or("missing project file contents")?;
        if files.insert(name, data).is_some() {
            return Err(format!("duplicate project file {name}"));
        }
    }
    let read = |name: &str| -> Check<String> {
        let data = files
            .get(name)
            .ok_or_else(|| format!("{name} is not in this project"))?;
        let limit = if name.ends_with(".cw") { 65536 } else { 16384 };
        if data.len() > limit {
            return Err(format!("{name} exceeds {limit} bytes"));
        }
        Ok((*data).to_owned())
    };
    if matches!(mode, 54 | 55) {
        let labels = manifest.tasks.clone();
        let miss = System::witness(manifest, read, arrivals.ok_or("missing release trace")?)?;
        if mode == 55 {
            return miss.certificate();
        }
        let mut output = miss.report().to_owned();
        for (job, (src, host)) in miss.jobs().iter().zip(labels) {
            write!(
                output,
                "\0{}\t{src}\t{host}\t{}\t",
                job.program.name, job.limits.deadline_ns
            )
            .unwrap();
            for byte in &job.guest {
                write!(output, "{byte:02x}").unwrap();
            }
        }
        return Ok(output);
    }
    let instance = System::build(manifest, read)?;
    if let Some(trace) = arrivals {
        return instance.simulate(trace);
    }
    if matches!(mode, 27 | 34 | 52) {
        return instance.certificate();
    }
    // Describe the exact proposed jobs, in manifest order. The validated
    // identifiers and path labels contain neither tabs nor zero bytes.
    let mut output = instance.report();
    let mixed = if mode == 51 {
        Some(instance.fifo()?)
    } else {
        None
    };
    for (i, (job, (src, host))) in instance
        .jobs
        .iter()
        .zip(&instance.manifest.tasks)
        .enumerate()
    {
        let a = &job.limits;
        write!(
            output,
            "\0{}\t{src}\t{host}\t{}\t{}\t{}\t{}\t{}\t",
            job.program.name, a.slot.phase, a.slot.period, a.wake_ns, a.slot.length, a.deadline_ns
        )
        .unwrap();
        if let Some(q) = &mixed {
            let rule = if job.program.release == Release::Every {
                "every"
            } else {
                "sporadic"
            };
            write!(output, "{rule}\t{}\t", q.bound(i).ok_or("missing charge")?).unwrap();
        }
        for byte in &job.guest {
            write!(output, "{byte:02x}").unwrap();
        }
    }
    Ok(output)
}

// A failed exploration always returns an error. When replay succeeds the
// optional second field is a complete .cwt file. Neither source nor
// diagnostics may contain a zero byte in the editor protocol.
fn explore_case(
    source: &str,
    name: &str,
    project: Option<&crate::project::Project>,
) -> Check<String> {
    crate::contract::examine_with(source, name, crate::contract::MAX_CASES, |failure| {
        let (why, case) = failure.reproduce(project);
        match case {
            Some(case) => format!("{why}\0{}", case.suite),
            None => why,
        }
    })
}

// Ordered source units. Only names explicitly supplied by the editor exist.
fn sources(mode: u32, text: &str) -> Check<String> {
    use crate::project::{Claim, Project};
    let mut fields = text.split('\0');
    let manifest = fields.next().unwrap_or("").to_string();
    let config = fields.next().ok_or("missing host field")?;
    let mut content = std::collections::BTreeMap::new();
    while let Some(label) = fields.next() {
        let body = fields.next().ok_or("missing file body")?;
        if content.insert(label, body).is_some() {
            return Err(format!("duplicate supplied file {label}"));
        }
    }
    let project = Project::load(manifest, |name| {
        content
            .get(name)
            .map(|s| s.to_string())
            .ok_or_else(|| format!("{name} is not in this project"))
    })?;
    let source = project.source();
    check_definitions(source).map_err(|why| project.locate(why))?;
    if mode == 37 {
        return Ok(source.to_string());
    }
    if mode == 49 {
        return explore_case(source, config, Some(&project)).map_err(|why| project.locate(why));
    }
    let program = compile(source)?;
    let host = Profile::parse(config)?;
    let module = wasm(&program, &host)?;
    let proof = refine::attest(&program, &host, source, config, &module)?;
    Ok(project.certificate(proof, Claim::Delivered))
}

// The route parser runs without path resolution. Its only inputs are
// the manifest, a trace (when replaying) and the explicitly supplied
// source/profile strings. A missing file cannot trigger network I/O.
fn route_project(mode: u32, text: &str) -> Check<String> {
    use std::collections::BTreeMap;
    let mut parts = text.split('\0');
    let document = parts.next().ok_or("missing route")?;
    let trace = parts.next().ok_or("missing trace field")?;
    let mut files = BTreeMap::new();
    while let Some(name) = parts.next() {
        let data = parts.next().ok_or("missing route file contents")?;
        if name.is_empty() || name.len() > 128 || files.len() >= 64 {
            return Err("invalid or excessive route file names".into());
        }
        if files.insert(name, data).is_some() {
            return Err(format!("duplicate route file {name}"));
        }
    }
    let network = crate::route::Route::load(document, |name| {
        let Some(data) = files.get(name) else {
            return Err(format!("{name} is missing from this route"));
        };
        if data.len() > 65536 {
            return Err(format!("{name} exceeds 64 KiB"));
        }
        Ok((*data).to_owned())
    })?;
    let result = network.analyze()?;
    match mode {
        56 => Ok(result.report()),
        57 => result.lineage(trace),
        58 => result.certificate(),
        59 => result.replay(trace),
        _ => Err("unknown route request".into()),
    }
}

fn execute(mode: u32, source: &[u8], metrics: &mut Vec<i64>) -> Check<String> {
    let s = std::str::from_utf8(source).map_err(|_| "invalid UTF-8")?;
    if matches!(mode, 61 | 62) {
        use crate::contract::{Group, LibrarySource};
        let texts = s.split('\0').map(LibrarySource::Text).collect::<Vec<_>>();
        let group = Group::new(&texts, mode == 62)?;
        metrics.extend([group.total() as i64, group.reused() as i64]);
        return Ok(group.plan());
    }
    if matches!(mode, 56..=59) {
        return route_project(mode, s);
    }
    if matches!(mode, 37 | 38 | 49) {
        return sources(mode, s);
    }
    if matches!(mode, 26 | 27 | 33..=35 | 51..=55) {
        return project(mode, s);
    }
    let mut parts = s.splitn(4, '\0');
    let source = parts.next().unwrap();
    if mode == 50 {
        return append_tests(
            source,
            parts.next().unwrap_or(""),
            parts.next().unwrap_or(""),
        );
    }
    if mode == 48 {
        return explore_case(source, parts.next().unwrap_or(""), None);
    }
    if mode == 47 {
        return crate::inspect(source, true);
    }
    if mode == 46 {
        return crate::format_source(source);
    }
    if mode == 42 {
        return crate::compare_return(
            source,
            parts.next().unwrap_or(""),
            parts.next().unwrap_or(""),
        );
    }
    if mode == 41 {
        let h = Profile::parse(parts.next().unwrap_or(""))?;
        return Ok(crate::simulate(source, &h, parts.next().unwrap_or(""))?.frames);
    }
    if mode == 39 {
        return crate::contract::examine(
            source,
            parts.next().unwrap_or(""),
            crate::contract::MAX_CASES,
        );
    }
    if mode == 36 {
        return test_program(source, parts.next().unwrap_or(""));
    }
    if mode == 32 {
        return check_definitions(source);
    }
    if mode == 31 || mode == 45 {
        let calls = parts
            .next()
            .unwrap_or("")
            .lines()
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .map(str::to_owned)
            .collect::<Vec<_>>();
        return if mode == 45 {
            crate::trace_calls(source, &calls, true)
        } else {
            crate::evaluate(source, &calls)
        };
    }
    let p = compile(source)?;
    if mode == 1 {
        let c = prove(&p, 50_000)?;
        return Ok(format!("Exhaustive check passed\n{} reachable states\n{} transitions\n{} rejected by preconditions",c.states,c.transitions,c.refused));
    }
    if mode == 40 {
        return crate::contract::candidate(
            &p,
            parts.next().unwrap_or(""),
            parts.next().unwrap_or(""),
        );
    }
    if mode == 30 {
        return crate::contract::cases(&p, parts.next().unwrap_or(""));
    }
    if matches!(mode, 28 | 29 | 43 | 44) {
        use crate::contract::{explore, Scope};
        return explore(
            &p,
            match mode {
                28 => Scope::Outputs,
                29 => Scope::Transition,
                43 => Scope::PackedOutputs,
                _ => Scope::PackedTransition,
            },
            crate::contract::MAX_CASES,
        );
    }
    if mode == 2 {
        return Ok(smt(&p));
    }
    if mode == 3 {
        return Ok(vc(&p));
    }
    if mode == 60 {
        return Ok(p.slots());
    }
    if mode == 4 {
        return Ok(p.listing());
    }
    let profile = parts.next().unwrap_or("");
    let h = Profile::parse(profile)?;
    let r = analyze(&p, &h);
    if mode == 0 {
        metrics.extend([
            p.code.len() as i64,
            p.period.into(),
            p.deadline.into(),
            h.phase.into(),
            h.skew.into(),
            r.cost,
            h.jitter.into(),
            r.response,
            capacity(&p, &h) as i64,
            core::WORKSPACE as i64,
        ]);
        if let Some(w) = &r.window {
            let (lo, hi) = w.band(p.period, h.skew);
            let (x, m) = w.best(p.period);
            metrics.extend([lo, hi, x, m, w.lower, w.upper]);
        }
        let result = r.display(&p, &h);
        return if r.errors.is_empty() {
            Ok(result)
        } else {
            Err(result)
        };
    }
    match mode {
        5 => replay(&p, &h, parts.next().unwrap_or("")),
        6 => lean(&p, &h),
        7 => rust(&p, &h),
        8 => bus(&p, &h, parts.next().unwrap_or("")),
        10 => Ok(include_str!("../proofs/Wasm.lean").to_owned()),
        11 => Ok(guard::Guard::new(&p, &h)?.rtl()),
        12 => guard::Guard::new(&p, &h)?.replay(parts.next().unwrap_or("")),
        13 => guard::lean(&p, &h),
        14 => {
            let g = guard::Guard::new(&p, &h)?;
            let fields: Vec<_> = parts.next().unwrap_or("").split_whitespace().collect();
            if let [gap, age] = fields.as_slice() {
                g.limits_from(gap, age)
            } else {
                Err("Enter both limits as whole microseconds.".into())
            }
        }
        15 => refine::certificate(&p, &h, &wasm(&p, &h)?),
        16 => {
            let b = refine::Bounds::new(&p, &h)?;
            let bytes = |xs: &[(String, core::Port)]| {
                xs.iter()
                    .map(|(_, q)| if q.bit { 1 } else { 4 })
                    .sum::<i64>()
            };
            metrics.extend([
                b.normal as i64,
                b.begin as i64,
                b.finish as i64,
                b.paired as i64,
                b.structural_finish as i64,
                b.reset as i64,
                b.commit as i64,
                b.stale as i64,
                i64::from(b.try_witness),
                bytes(&p.inputs),
                bytes(&p.outputs),
                r.cost,
                h.commit.into(),
                b.reachable_begin as i64,
            ]);
            Ok(b.summary(false))
        }
        17 | 18 => {
            let words = parts
                .next()
                .unwrap_or("")
                .split_whitespace()
                .collect::<Vec<_>>();
            let offer = refine::offer(&words)?;
            if mode == 18 {
                return refine::quoted(&p, &h, offer);
            }
            let q = offer.quote(&p, &h)?;
            metrics.extend([
                q.front as i64,
                q.back as i64,
                q.all as i64,
                q.front_ns as i64,
                q.back_ns as i64,
                q.ceiling as i64,
            ]);
            refine::price(&p, &h, &words)
        }
        24 => refine::expansion(&p, &h, source, profile),
        25 => refine::attest(&p, &h, source, profile, &wasm(&p, &h)?),
        19..=23 => {
            let d = domain::Domain::parse(&p, &h, parts.next().unwrap_or(""))?;
            match mode {
                19 => {
                    let t = d.timing();
                    metrics.extend([
                        t.period,
                        t.phase,
                        t.response,
                        t.oldest,
                        t.early,
                        t.late,
                        t.setup,
                        t.hold,
                        t.target,
                        t.uncertainty,
                        t.due,
                        t.age,
                        t.first(),
                        t.last(),
                        t.center(),
                        t.ceiling(),
                    ]);
                    d.describe()
                }
                20 | 21 => d.replay(parts.next().unwrap_or(""), mode == 21),
                22 => d.lean(),
                _ => d.rust(),
            }
        }
        9 => {
            use std::fmt::Write;
            let raw = wasm(&p, &h)?;
            let mut hex = String::with_capacity(raw.len() * 2);
            for byte in raw {
                write!(hex, "{byte:02x}").unwrap();
            }
            Ok(hex)
        }
        _ => Err("unknown operation".into()),
    }
}

#[no_mangle]
pub extern "C" fn evaluate(mode: u32) -> u32 {
    SESSION.with_borrow_mut(|b| {
        b.metrics.clear();
        let r = execute(mode, &b.input, &mut b.metrics);
        let status = r.is_err() as u32;
        b.out = r.unwrap_or_else(|s| s);
        status
    })
}
#[no_mangle]
pub extern "C" fn result_ptr() -> *const u8 {
    SESSION.with_borrow(|b| b.out.as_ptr())
}
#[no_mangle]
pub extern "C" fn result_len() -> usize {
    SESSION.with_borrow(|b| b.out.len())
}
#[no_mangle]
pub extern "C" fn metric(index: usize) -> f64 {
    SESSION.with_borrow(|b| b.metrics.get(index).map_or(f64::NAN, |n| *n as f64))
}
