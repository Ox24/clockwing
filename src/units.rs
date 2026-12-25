//! File handling for the CLI. Keep an immutable copy of every input for
//! verification and export. The source files are local to the manifest.
use super::diagnostic;
use clockwing_lang::{
    project::{Claim, Project},
    Check,
};
use std::{fs, path::Path};

pub(super) enum Unit {
    Single(String, String),
    Multiple(String, Project),
}

impl std::ops::Deref for Unit {
    type Target = str;
    fn deref(&self) -> &str {
        match self {
            Self::Single(_, s) => s,
            Self::Multiple(_, p) => p.source(),
        }
    }
}

fn plain(path: &Path, limit: usize) -> Check<String> {
    let info = fs::symlink_metadata(path).map_err(|why| format!("{} — {why}", path.display()))?;
    if !info.is_file() {
        return Err(format!("expected a regular file at {}", path.display()));
    }
    let s = path.to_str().ok_or("expected a UTF-8 path")?;
    String::from_utf8(super::delivery::binary(s, limit)?)
        .map_err(|_| format!("{s} — expected UTF-8"))
}

pub(super) fn read(s: &str) -> Check<Unit> {
    let path = Path::new(s);
    if path.extension().is_none_or(|x| x != "cwp") {
        return super::read(s).map(|src| Unit::Single(s.into(), src));
    }
    let dir = path.parent().ok_or("expected a project file")?;
    let manifest = plain(path, 16384)?;
    let project =
        Project::load(manifest.clone(), |name| plain(&dir.join(name), 65536)).map_err(|why| {
            if why.starts_with("project line ") {
                diagnostic::file(s, &manifest, why)
            } else {
                why
            }
        })?;
    let unit = Unit::Multiple(s.into(), project);
    clockwing_lang::check_definitions(&unit).map_err(|why| unit.locate(why))?;
    Ok(unit)
}

pub(super) fn format_file(args: &[String]) -> Check<()> {
    use std::io::Write;
    let [path, options @ ..] = args else {
        return Err(super::HELP.into());
    };
    let from = Path::new(path);
    let extension = from.extension().and_then(|x| x.to_str());
    if !matches!(extension, Some("cw" | "cwt")) {
        return Err("format a single structured .cw or .cwt file".into());
    }
    let input = plain(from, 65536)?;
    let formatted =
        clockwing_lang::format_source(&input).map_err(|why| diagnostic::file(path, &input, why))?;
    match options {
        [] => std::io::stdout()
            .lock()
            .write_all(formatted.as_bytes())
            .map_err(|why| why.to_string()),
        [flag] if flag == "--check" => {
            if input == formatted {
                Ok(())
            } else {
                let row = input
                    .split_inclusive('\n')
                    .zip(formatted.split_inclusive('\n'))
                    .take_while(|(a, b)| a == b)
                    .count()
                    + 1;
                Err(format!("{path} — formatting differs at line {row}"))
            }
        }
        [flag, out] if flag == "--out" => {
            if from.extension() != Path::new(out).extension() {
                return Err("use the same extension for the formatted file".into());
            }
            super::deployment::put(Path::new(""), out, formatted.as_bytes())
        }
        _ => Err(super::HELP.into()),
    }
}

/// The same source and tests ship with the CLI, browser and source tree.
/// A destination is always a new directory. Never merge with a user's files.
pub(super) fn new_project(path: &str) -> Check<String> {
    let dir = Path::new(path);
    if path.starts_with('-') || path.is_empty() || dir.file_name().is_none() {
        return Err("supply a new directory, for example 'clockwing new demo'".into());
    }
    fs::create_dir(dir).map_err(|why| {
        if why.kind() == std::io::ErrorKind::AlreadyExists {
            format!("{path} already exists — choose a new directory")
        } else {
            format!("cannot create {path} — {why}")
        }
    })?;
    macro_rules! starter {
        ($($name:literal),+ $(,)?) => {
            $(super::deployment::put(dir, $name, include_bytes!(concat!("../projects/start/", $name)))?;)+
        };
    }
    starter!(
        "main.cw",
        "main.cwt",
        "app.cwp",
        "entry.cw",
        "example.host",
        "calls.cwr",
        "README.md"
    );
    Ok(format!(
        "Created a Clockwing project in {path}\n\
        Edit main.cw and main.cwt. From this directory run\n  \
        clockwing test main.cw main.cwt\n  \
        clockwing check app.cwp example.host\n\
        The profile contains hypothetical costs. See README.md for verification."
    ))
}

pub(super) fn link(input: &str, output: &str) -> Check<String> {
    let Unit::Multiple(_, project) = read(input)? else {
        return Err("expected a .cwp project".into());
    };
    let path = Path::new(output);
    if path.extension().is_none_or(|x| x != "cw") {
        return Err("supply a new .cw file".into());
    }
    super::deployment::put(Path::new(""), output, project.source().as_bytes())?;
    Ok(format!(
        "Linked {} files · {} bytes written to {output}",
        project.files().len(),
        project.source().len()
    ))
}

pub(super) fn case_path(path: &str) -> Check<&str> {
    if Path::new(path).extension().is_none_or(|x| x != "cwt") {
        return Err("supply a new .cwt file after --save-case".into());
    }
    Ok(path)
}

impl Unit {
    pub(super) fn violation(
        &self,
        v: clockwing_lang::contract::Violation<'_>,
        save: Option<&str>,
    ) -> String {
        let project = match self {
            Self::Single(..) => None,
            Self::Multiple(_, p) => Some(p),
        };
        let Some(path) = save else {
            return v.describe(project);
        };
        let (why, case) = v.reproduce(project);
        let Some(case) = case else {
            return why;
        };
        // Open only after replay. create_new refuses existing files, including
        // symlinks. A saved diagnostic never turns the failed check green.
        match super::deployment::put(Path::new(""), path, case.suite.as_bytes()) {
            Ok(()) => format!("{why}\nSaved failing test to {}", diagnostic::label(path)),
            Err(e) => format!("{why}\nCould not save the test · {}", diagnostic::label(&e)),
        }
    }

    pub(super) fn feasible(&self, p: &clockwing_lang::Program, save: Option<&str>) -> Check<()> {
        super::feasible_with(p, Some(self), |v| self.violation(v, save))
    }

    pub(super) fn compile(&self) -> Check<clockwing_lang::Program> {
        clockwing_lang::compile(self).map_err(|why| self.locate(why))
    }

    pub(super) fn locate(&self, why: String) -> String {
        match self {
            Self::Single(path, src) => diagnostic::file(path, src, why),
            Self::Multiple(path, p) => diagnostic::project(path, p, why),
        }
    }

    pub(super) fn proof(&self, script: String, scope: Claim) -> String {
        match self {
            Self::Single(..) => script,
            Self::Multiple(_, p) => p.certificate(script, scope),
        }
    }

    pub(super) fn validate(&self, log: &str) -> Check<String> {
        if let Self::Multiple(_, p) = self {
            let checked = super::delivery::declarations(log)?;
            for name in ["ProjectProof.linked", "ProjectProof.verified"] {
                if !checked.contains(name) {
                    return Err(format!("missing checked Lean declaration {name}"));
                }
            }
            return Ok(format!(
                "ProjectProof.verified · checked manifest and {} original source files\n",
                p.files().len()
            ));
        }
        Ok(String::new())
    }

    pub(super) fn export(&self, dir: &Path) -> Check<()> {
        if let Self::Multiple(_, p) = self {
            let dest = dir.join("units");
            fs::create_dir(&dest).map_err(|why| format!("{} — {why}", dest.display()))?;
            super::deployment::put(&dest, "project.cwp", p.manifest().as_bytes())?;
            for (name, data) in p.files() {
                super::deployment::put(&dest, name, data.as_bytes())?
            }
        }
        Ok(())
    }
}
