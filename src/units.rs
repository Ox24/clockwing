//! File handling for the CLI. Keep an immutable copy of every input for
//! verification and export. The source files are local to the manifest.
use clockwing_lang::{
    project::{Claim, Project},
    Check,
};
use std::{fs, path::Path};

pub(super) enum Unit {
    Single(String),
    Multiple(Project),
}

impl std::ops::Deref for Unit {
    type Target = str;
    fn deref(&self) -> &str {
        match self {
            Self::Single(s) => s,
            Self::Multiple(p) => p.source(),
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
        return super::read(s).map(Unit::Single);
    }
    let dir = path.parent().ok_or("expected a project file")?;
    let project = Project::load(plain(path, 16384)?, |name| plain(&dir.join(name), 65536))?;
    clockwing_lang::check_definitions(project.source()).map_err(|why| project.locate(why))?;
    Ok(Unit::Multiple(project))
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
    let formatted = clockwing_lang::format_source(&input)?;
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

pub(super) fn link(input: &str, output: &str) -> Check<String> {
    let Unit::Multiple(project) = read(input)? else {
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

impl Unit {
    pub(super) fn locate(&self, why: String) -> String {
        match self {
            Self::Single(_) => why,
            Self::Multiple(p) => p.locate(why),
        }
    }

    pub(super) fn proof(&self, script: String, scope: Claim) -> String {
        match self {
            Self::Single(_) => script,
            Self::Multiple(p) => p.certificate(script, scope),
        }
    }

    pub(super) fn validate(&self, log: &str) -> Check<String> {
        if let Self::Multiple(p) = self {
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
        if let Self::Multiple(p) = self {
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
