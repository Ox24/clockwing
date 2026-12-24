//! Ordered, reproducible source projects. The manifest has no executable
//! directives. The resolver is supplied by the CLI or an in-memory client.
use crate::{refine::origin, Check};
use std::fmt::Write;

#[derive(Debug)]
pub struct Project {
    manifest: String,
    files: Vec<(String, String)>,
    linked: String,
}

#[derive(Clone, Copy)]
pub enum Claim {
    Library,
    Delivered,
    Expansion,
}

fn filename(name: &str) -> bool {
    let Some(s) = name.strip_suffix(".cw") else {
        return false;
    };
    let bytes = s.as_bytes();
    if !(1..=48).contains(&s.len())
        || !bytes[0].is_ascii_lowercase()
        || !bytes
            .iter()
            .all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || *c == b'_')
    {
        return false;
    }
    // Reserve portable filenames even on hosts that permit device names.
    !(matches!(s, "con" | "aux" | "prn" | "nul")
        || (s.len() == 4 && matches!(&s[..3], "com" | "lpt") && matches!(bytes[3], b'1'..=b'9')))
}

pub fn names(manifest: &str) -> Check<Vec<&str>> {
    if manifest.len() > 16384 {
        return Err("project manifest exceeds 16 KiB".into());
    }
    let mut list = Vec::new();
    for (i, line) in manifest.split('\n').enumerate() {
        let mut row = line
            .split('#')
            .next()
            .unwrap()
            .split(|c: char| c == ' ' || ('\t'..='\r').contains(&c))
            .filter(|s| !s.is_empty());
        let Some(cmd) = row.next() else { continue };
        let name = row.next().unwrap_or("");
        if cmd != "source" || !filename(name) || row.next().is_some() {
            return Err(format!(
                "project line {} — expected 'source name.cw' with a local lower-case filename",
                i + 1
            ));
        }
        if list.contains(&name) {
            return Err(format!("project line {} — duplicate file {name}", i + 1));
        }
        if list.len() >= 16 {
            return Err("a project accepts at most 16 source files".into());
        }
        list.push(name);
    }
    if list.is_empty() {
        return Err("a project needs at least one source file".into());
    }
    Ok(list)
}

/// One linked line corresponds to one source file and local line. Include
/// the empty last line when a unit has its own trailing line feed.
#[derive(Default)]
pub(crate) struct SourceMap(Vec<(String, usize)>);
impl SourceMap {
    pub(crate) fn get(&self, mut n: usize) -> Option<(&str, usize)> {
        if n == 0 {
            return None;
        }
        for (file, rows) in &self.0 {
            if n <= *rows {
                return Some((file, n));
            }
            n -= rows;
        }
        None
    }
}

impl Project {
    pub(crate) fn lines(&self) -> SourceMap {
        SourceMap(
            self.files
                .iter()
                .map(|(name, text)| {
                    (
                        name.clone(),
                        text.bytes().filter(|c| *c == b'\n').count() + 1,
                    )
                })
                .collect(),
        )
    }

    /// Keep terminal output tied to the original files. The machine format
    /// uses linked line numbers so that it agrees with a linked .cw input.
    pub fn trace_calls(&self, calls: &[String], frames: bool) -> Check<String> {
        crate::compiler::trace_source(self.source(), calls, frames, self.lines())
            .map_err(|why| self.locate(why))
    }
    pub fn load(manifest: String, mut file: impl FnMut(&str) -> Check<String>) -> Check<Self> {
        let mut files = vec![];
        let mut linked = String::new();
        // Validate the entire manifest before doing any file I/O.
        for label in names(&manifest)? {
            let text = file(label)?;
            if text.is_empty() {
                return Err(format!("empty source file {label}"));
            }
            if text.len() >= 65536 - linked.len() {
                return Err("linked source exceeds 64 KiB".into());
            }
            linked.push_str(&text);
            linked.push('\n');
            files.push((label.to_owned(), text));
        }
        Ok(Self {
            manifest,
            files,
            linked,
        })
    }

    pub fn source(&self) -> &str {
        &self.linked
    }
    pub fn manifest(&self) -> &str {
        &self.manifest
    }
    pub fn files(&self) -> &[(String, String)] {
        &self.files
    }

    /// Map an error in the expanded source back to its original file.
    pub fn locate(&self, message: String) -> String {
        let Some((_, tail)) = message.split_once("line ") else {
            return message;
        };
        let Ok(n) = tail
            .split(|c: char| !c.is_ascii_digit())
            .next()
            .unwrap_or("")
            .parse::<usize>()
        else {
            return message;
        };
        match self.lines().get(n) {
            Some((file, line)) => format!("{file}:{line} · {message}"),
            None => message,
        }
    }

    pub fn certificate(&self, mut s: String, scope: Claim) -> String {
        origin::library(&mut s, include_str!("../proofs/Project.lean"));
        s.push_str("\nnamespace ProjectProof\nopen ClockwingFront ClockwingProject\nset_option maxHeartbeats 32000000\nset_option maxRecDepth 100000\nset_option Elab.async false\n");
        origin::bytes(&mut s, "manifest", self.manifest.as_bytes());
        for (i, (_, body)) in self.files.iter().enumerate() {
            origin::bytes(&mut s, &format!("file{i}"), body.as_bytes());
        }
        let pairs = self
            .files
            .iter()
            .enumerate()
            .map(|(i, (key, _))| format!("({:?}, file{i})", key.as_bytes()))
            .collect::<Vec<_>>()
            .join(",\n  ");
        let (ns, extra, conclusion, witness) = match scope {
            Claim::Library => (
                "LibraryProof",
                "",
                "Functions.Checked source",
                "_,linked,LibraryProof.verified",
            ),
            Claim::Delivered => (
                "Origin",
                " caps",
                "Delivered source Origin.profile Delivery.published caps",
                "_,_,linked,Origin.from_source",
            ),
            Claim::Expansion => (
                "Origin",
                "",
                "ClockwingFront.read source = some Origin.expected",
                "_,linked,Origin.expansion",
            ),
        };
        writeln!(
            s,
            "def files : ClockwingProject.Files := [\n  {pairs}]
theorem linked : ClockwingProject.assemble manifest files = some {ns}.source := by decide +kernel
theorem verified : ∃ source{extra}, ClockwingProject.assemble manifest files = some source ∧
    {conclusion} := ⟨{witness}⟩
#print axioms linked
#print axioms verified
end ProjectProof"
        )
        .unwrap();
        s
    }
}
