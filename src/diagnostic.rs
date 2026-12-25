//! Present one diagnostic using exactly the bytes passed to the reader.
//! No fallback read from the filesystem. Only source diagnostics get
//! excerpts, never errors from a solver, host runtime or another tool.
use clockwing_lang::project::{position, Project};
use std::path::Path;

pub(super) fn label(path: &str) -> String {
    path.chars()
        .filter(|c| {
            !c.is_control()
                && !matches!(*c,
        '\u{202a}'..='\u{202e}' | '\u{2066}'..='\u{2069}')
        })
        .collect()
}

fn excerpt(line: &str, column: Option<usize>) -> (usize, String, String) {
    // Program tokens are ASCII. Expand tabs to four-column stops. Replace
    // all non-ASCII and terminal controls in untrusted source comments.
    let index = column.map_or_else(
        || line.len() - line.trim_start_matches([' ', '\t']).len(),
        |c| c.saturating_sub(1).min(line.len()),
    );
    let mut row = String::new();
    let mut point = 0;
    for (i, c) in line.char_indices() {
        if i <= index {
            point = row.len()
        }
        match c {
            '\t' => row.extend(std::iter::repeat_n(' ', 4 - row.len() % 4)),
            ' '..='~' => row.push(c),
            _ => row.push('?'),
        }
        // Display at most a short window, including on a single-line file.
        if i >= index && row.len() > point + 100 {
            break;
        }
    }
    if index == line.len() {
        point = row.len()
    }
    const WIDTH: usize = 96;
    let left = point
        .saturating_sub(34)
        .min(row.len().saturating_sub(WIDTH));
    let right = (left + WIDTH).min(row.len());
    let prefix = if left > 0 { "..." } else { "" };
    let suffix = if right < row.len() { "..." } else { "" };
    let visible = format!("{prefix}{}{suffix}", &row[left..right]);
    let offset = prefix.len() + point - left;
    let token = row[point..right]
        .bytes()
        .take_while(|c| c.is_ascii_alphanumeric() || *c == b'_')
        .count();
    let marker = format!(
        "{}^{}",
        " ".repeat(offset),
        "~".repeat(token.saturating_sub(1))
    );
    (index + 1, visible, marker)
}

// File coordinates name the original unit. Strip only the redundant
// primary location, which may have referred to a different linked row.
fn compact(why: &str) -> String {
    let Some((line, column)) = position(why) else {
        return why.into();
    };
    let at = match column {
        Some(col) => format!("line {line} column {col}"),
        None => format!("line {line}"),
    };
    let Some((left, right)) = why.split_once(&at) else {
        return why.into();
    };
    let before = if left.is_empty() || left.ends_with(" · ") {
        left.to_string()
    } else if matches!(left, "profile " | "test " | "simulation " | "project ") {
        format!("{} · ", left.trim())
    } else {
        return why.into();
    };
    match right
        .strip_prefix(" — ")
        .or_else(|| right.strip_prefix(" · "))
    {
        Some(rest) => format!("{before}{rest}"),
        None => why.into(),
    }
}

fn render(path: &str, source: &str, line: usize, column: Option<usize>, why: String) -> String {
    let Some(raw) = source.split('\n').nth(line - 1) else {
        return why;
    };
    let (col, text, marker) = excerpt(raw.trim_end_matches('\r'), column);
    let at = format!("{}:{line}:{col}", label(path));
    // Symbolic counterexamples already include the failing statement, the
    // call path and the replay command. Keep those together.
    if why.contains('\n') {
        return format!("{at}: error: {why}");
    }
    let why = compact(&why);
    let width = line.to_string().len();
    format!(
        "{at}: error: {why}\n{line:>width$} | {text}\n{:width$} | {marker}",
        ""
    )
}

pub(super) fn file(path: &str, source: &str, why: String) -> String {
    match position(&why) {
        Some((line, column)) => render(path, source, line, column, why),
        None => why,
    }
}

pub(super) fn project(path: &str, p: &Project, why: String) -> String {
    if let Some((line, col)) = position(&why) {
        if let Some((name, body, local)) = p.location(line) {
            let why = if why.starts_with("counterexample ·") {
                why.replacen(&format!(" · line {line} · "), " · ", 1)
            } else {
                why
            };
            let at = Path::new(path).with_file_name(name);
            return render(&at.to_string_lossy(), body, local, col, why);
        }
    }
    why
}
