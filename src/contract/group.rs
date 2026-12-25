//! Plan the obligations of a group of ordered sources. A candidate is
//! never an accepted proof. The independent reader checks both images.
use crate::compiler::{scoped, ParsedLibrary};
use crate::{project::Project, Check};
use std::fmt::Write;

#[derive(Clone, Copy)]
pub enum LibrarySource<'a> {
    Text(&'a str),
    Project(&'a Project),
}

impl<'a> LibrarySource<'a> {
    pub(super) fn text(self) -> &'a str {
        match self {
            Self::Text(s) => s,
            Self::Project(p) => p.source(),
        }
    }
}

pub(super) struct Link {
    pub from: usize,
    pub tokens: usize,
    pub count: usize,
    pub rows: Vec<usize>,
}

pub(super) struct Item<'a> {
    pub source: LibrarySource<'a>,
    pub library: ParsedLibrary<'a>,
    pub link: Option<Link>,
}

/// A closed, in-memory proof plan over immutable inputs.
pub struct Group<'a> {
    pub(super) items: Vec<Item<'a>>,
    pub(super) fresh: bool,
}

fn candidate(from: usize, a: &ParsedLibrary<'_>, b: &ParsedLibrary<'_>) -> Option<Link> {
    let common = a
        .tokens
        .iter()
        .zip(&b.tokens)
        .take_while(|(x, y)| x == y)
        .count();
    let count = a
        .through
        .iter()
        .zip(&b.through)
        .take_while(|(x, y)| x == y && **x <= common)
        .count();
    if count == 0 {
        return None;
    }
    let tokens = a.through[count - 1];
    let rows = a
        .programs
        .iter()
        .zip(&b.programs)
        .take(count)
        .enumerate()
        .filter_map(|(i, (old, new))| {
            (old.deadline == 0 && new.deadline == 0 && old.name == new.name && old.code == new.code)
                .then_some(i)
        })
        .collect::<Vec<_>>();
    (!rows.is_empty()).then_some(Link {
        from,
        tokens,
        count,
        rows,
    })
}

impl<'a> Group<'a> {
    /// Each recipient uses at most one earlier document. Prefer the
    /// largest number of reusable members, then the earliest donor.
    pub fn new(sources: &[LibrarySource<'a>], fresh: bool) -> Check<Self> {
        if !(2..=8).contains(&sources.len()) {
            return Err("a group needs between 2 and 8 programs or projects".into());
        }
        let mut items: Vec<Item<'a>> = Vec::new();
        for (i, &source) in sources.iter().enumerate() {
            let library =
                scoped(source.text()).map_err(|why| format!("document {} · {why}", i + 1))?;
            let mut link: Option<Link> = None;
            if !fresh {
                for (from, prior) in items.iter().enumerate() {
                    if let Some(next) = candidate(from, &prior.library, &library) {
                        if link
                            .as_ref()
                            .is_none_or(|old| next.rows.len() > old.rows.len())
                        {
                            link = Some(next);
                        }
                    }
                }
            }
            items.push(Item {
                source,
                library,
                link,
            });
        }
        Ok(Self { items, fresh })
    }

    pub fn total(&self) -> usize {
        self.items.iter().map(|d| d.library.programs.len()).sum()
    }
    pub fn reused(&self) -> usize {
        self.items
            .iter()
            .filter_map(|d| d.link.as_ref())
            .map(|l| l.rows.len())
            .sum()
    }
    pub fn is_fresh(&self) -> bool {
        self.fresh
    }
    pub fn size(&self) -> usize {
        self.items.len()
    }
    pub fn donor(&self, doc: usize) -> Option<usize> {
        self.items.get(doc)?.link.as_ref().map(|l| l.from)
    }
    pub fn project(&self, doc: usize) -> bool {
        matches!(
            self.items.get(doc).map(|d| d.source),
            Some(LibrarySource::Project(_))
        )
    }

    /// The CLI and the workbench expose the same proposed assignment.
    /// Documents are one-based. Member positions are zero-based, matching
    /// list positions in the corresponding Lean theorem.
    pub fn plan(&self) -> String {
        let mode = if self.fresh { "fresh" } else { "reuse" };
        let mut text = format!(
            "clockwing-plan\t1\t{}\t{mode}\t{}\n",
            env!("CARGO_PKG_VERSION"),
            self.items.len()
        );
        text.push_str(
            "document\tmember\tfunction\toperations\tcells\tcheck\tdonor\ttokens\tcount\n",
        );
        for (doc, item) in self.items.iter().enumerate() {
            for (i, p) in item.library.programs.iter().enumerate() {
                let (kind, from, tokens, count) = match &item.link {
                    Some(l) if l.rows.contains(&i) => ("reuse", l.from + 1, l.tokens, l.count),
                    _ if p.deadline != 0 => ("entry", 0, 0, 0),
                    _ => ("fresh", 0, 0, 0),
                };
                writeln!(
                    text,
                    "{}\t{i}\t{}\t{}\t{}\t{kind}\t{from}\t{tokens}\t{count}",
                    doc + 1,
                    p.name,
                    p.code.len(),
                    p.states.len()
                )
                .unwrap();
            }
        }
        text
    }
}
