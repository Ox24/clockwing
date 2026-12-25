//! Token-preserving layout for structured source and test units. Work
//! on one file at a time: an imported type may be declared in a sibling.
//! Never invent syntax, substitute a name, reorder fields or drop a note.
use super::{lex, Check};

const WIDTH: usize = 96;
const INDENT: usize = 4;
const MAX_GROUPS: usize = 96;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Piece<'a> {
    Word(&'a str),
    Note { text: &'a str, inline: bool },
}

fn pieces(text: &str) -> Check<Vec<Piece<'_>>> {
    if text.contains('\0') {
        return Err("unexpected NUL in source".into());
    }
    let tokens = lex(text)?;
    let mut at = 0;
    let mut result = Vec::with_capacity(tokens.len());
    for (i, line) in text.lines().enumerate() {
        let start = at;
        while at < tokens.len() && tokens[at].line == i + 1 {
            result.push(Piece::Word(tokens[at].word));
            at += 1;
        }
        // The structured language has line comments and no string tokens.
        if let Some(offset) = line.find("//") {
            result.push(Piece::Note {
                text: line[offset..].trim_end_matches([' ', '\t', '\r']),
                inline: start != at,
            });
        }
    }
    Ok(result)
}

enum Item<'a> {
    Word(&'a str),
    Note(&'a str, bool),
    Group(Group<'a>),
}
struct Group<'a> {
    left: &'a str,
    right: &'static str,
    items: Vec<Item<'a>>,
    width: usize,
    block: bool,
    multiline: bool,
}
impl Item<'_> {
    fn first(&self) -> &str {
        match self {
            Self::Word(w) => w,
            Self::Note(..) => "//",
            Self::Group(g) => g.left,
        }
    }
    fn last(&self) -> &str {
        match self {
            Self::Group(g) => g.right,
            other => other.first(),
        }
    }
    fn width(&self) -> usize {
        match self {
            Self::Word(w) => w.len(),
            Self::Note(..) => WIDTH + 1,
            Self::Group(g) => g.width,
        }
    }
    fn is_block(&self) -> bool {
        matches!(self, Self::Group(g) if g.block)
    }
}

fn tree<'a>(input: &mut &[Piece<'a>], depth: usize, close: &str) -> Check<Vec<Item<'a>>> {
    if depth > MAX_GROUPS {
        return Err("too many nested delimiters to format".into());
    }
    let mut items = vec![];
    while let Some((&p, tail)) = input.split_first() {
        *input = tail;
        let left = match p {
            Piece::Note { text, inline } => {
                items.push(Item::Note(text, inline));
                continue;
            }
            Piece::Word(w) => w,
        };
        let right = match left {
            "{" => "}",
            "(" => ")",
            "[" => "]",
            ")" | "}" | "]" => {
                if close == left {
                    return Ok(items);
                }
                return Err(format!("unmatched '{left}' while formatting"));
            }
            _ => {
                items.push(Item::Word(left));
                continue;
            }
        };
        let nested = tree(input, depth + 1, right)?;
        let braces = left == "{";
        let block = braces
            && (nested.iter().all(|i| matches!(i, Item::Note(..)))
                || nested.iter().any(|i| i.first() == ";" || i.is_block()));
        // Keep a short guard clause or one simple assignment on a line.
        let one = block
            && (nested.len() <= 5 || nested.first().is_some_and(|x| x.first() == "return"))
            && nested.last().is_some_and(|x| x.first() == ";")
            && nested.iter().filter(|x| x.first() == ";").count() == 1
            && !nested.iter().any(Item::is_block);
        let multiline = (block && !one)
            || nested.iter().any(|i| i.first() == "=>")
            || nested.last().is_some_and(|x| x.first() == ",");
        let width = if multiline {
            WIDTH + 1
        } else {
            2 + usize::from(braces && !nested.is_empty()) * 2 + flat_width(&nested)
        };
        items.push(Item::Group(Group {
            left,
            right,
            items: nested,
            width,
            block,
            multiline,
        }));
    }
    if !close.is_empty() {
        return Err(format!("missing '{close}' while formatting"));
    }
    Ok(items)
}

fn ends_value(previous: &str) -> bool {
    if matches!(
        previous,
        "return"
            | "if"
            | "else"
            | "in"
            | "for"
            | "while"
            | "match"
            | "assert"
            | "fallback"
            | "step"
            | "let"
            | "var"
            | "expect"
            | "refuse"
            | "accept"
    ) {
        return false;
    }
    matches!(previous, ")" | "]" | "}")
        || previous
            .as_bytes()
            .first()
            .is_some_and(u8::is_ascii_alphanumeric)
}

#[derive(Default, Clone, Copy)]
struct Previous<'a> {
    word: &'a str,
    unary: bool,
}
impl<'a> Previous<'a> {
    fn before(self, next: &str) -> bool {
        let p = self.word;
        if p.is_empty()
            || self.unary
            || matches!(p, "." | ".." | "..=" | "!")
            || matches!(next, "." | ".." | "..=" | "," | ";" | ":" | "?")
        {
            return false;
        }
        if matches!(next, "(" | "[") {
            return !ends_value(p);
        }
        if matches!(next, "ms" | "us" | "s") && p.as_bytes()[0].is_ascii_digit() {
            return false;
        }
        true
    }
    fn followed_by(self, word: &'a str) -> Self {
        Self {
            word,
            unary: word == "-" && !ends_value(self.word),
        }
    }
}

fn term_width(items: &[Item<'_>]) -> usize {
    let end = items
        .iter()
        .take(WIDTH)
        .position(|x| matches!(x.first(), "," | ";" | "//") || x.is_block())
        .unwrap_or(items.len());
    flat_width(&items[..end])
}

fn flat_width(items: &[Item<'_>]) -> usize {
    let mut n = 0;
    let mut prev = Previous::default();
    for x in items {
        n += usize::from(prev.before(x.first())) + x.width();
        if n > WIDTH {
            return WIDTH + 1;
        }
        prev = prev.followed_by(x.last());
    }
    n
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Layout {
    Module,
    Body,
    Fields,
    Inline,
}

#[derive(Default)]
struct Writer {
    out: String,
    col: usize,
    pending: usize,
}

impl Writer {
    fn line(&mut self, n: usize) {
        self.pending = self.pending.max(n);
    }
    fn put(&mut self, indent: usize, space: bool, text: &str) {
        if self.out.len() > 65536 {
            return;
        }
        if self.out.is_empty() || self.pending > 0 {
            if !self.out.is_empty() {
                self.out.extend(std::iter::repeat_n('\n', self.pending));
            }
            self.pending = 0;
            self.col = indent * INDENT;
            self.out.extend(std::iter::repeat_n(' ', self.col));
        } else if space {
            self.out.push(' ');
            self.col += 1;
        }
        self.out.push_str(text);
        self.col += text.len();
    }
    fn group(&mut self, g: &Group<'_>, depth: usize, space: bool, expanded: bool) {
        self.put(depth, space, g.left);
        let braces = g.left == "{";
        let multiline = g.multiline || expanded || self.col.saturating_sub(1) + g.width > WIDTH;
        if !g.items.is_empty() {
            if multiline {
                self.line(1);
                // The outer match is a statement block to its parent, but
                // its children are comma-separated arms, even when empty.
                let layout = if g.block && !g.items.iter().any(|i| i.first() == "=>") {
                    Layout::Body
                } else {
                    Layout::Fields
                };
                self.sequence(&g.items, depth + 1, layout, false);
                self.line(1);
            } else {
                self.sequence(&g.items, depth, Layout::Inline, braces);
            }
        }
        self.put(depth, braces && !g.items.is_empty() && !multiline, g.right);
    }
    fn sequence(&mut self, items: &[Item<'_>], depth: usize, layout: Layout, pad: bool) {
        let top = layout == Layout::Module;
        let body = layout == Layout::Body;
        let mut prev = Previous::default();
        let mut head = "";
        let mut contract = false;
        let mut last_block = false;
        let mut last_import = false;
        let mut note = false;
        let mut state = false;
        let mut clause = false;
        let mut wide_else = None;
        let mut at_start = true;
        let mut continued = false;
        for (i, x) in items.iter().enumerate() {
            if let Item::Note(text, inline) = x {
                if *inline {
                    self.pending = 0;
                } else {
                    if top && head.is_empty() && !note && prev.word == "}" {
                        self.line(2);
                    } else {
                        self.line(1);
                    }
                    note = true;
                }
                self.put(depth, *inline, text);
                self.line(1);
                continue;
            }
            let w = x.first();
            if top && head.is_empty() {
                if i > 0
                    && !note
                    && (matches!(w, "fn" | "test" | "entry" | "export" | "shared" | "module")
                        || last_block
                        || (last_import && w != "import"))
                {
                    self.line(2);
                }
                head = if matches!(w, "export" | "shared") {
                    "fn"
                } else {
                    w
                };
                contract = false;
            }
            if body && last_block && w != "else" {
                self.line(1);
            }
            if body && at_start {
                clause = w == "invariant"
                    && items[i + 1..]
                        .iter()
                        .find(|token| !matches!(token, Item::Note(..)))
                        .is_some_and(|token| token.first() == "{");
                if state && w != "state" && !clause {
                    self.line(2);
                }
                state = w == "state" || clause;
                at_start = false;
            }
            if self.pending > 0 {
                continued = false;
            }
            let mut indent = depth + usize::from(continued);
            if top && head == "fn" && matches!(w, "requires" | "ensures") {
                contract = true;
                self.line(1);
            }
            if top && contract {
                if x.is_block() {
                    self.line(1);
                } else {
                    indent += 1;
                }
            }
            if top
                && head == "entry"
                && w == "fallback"
                && self.col + 1 + flat_width(&items[i..]) > WIDTH
            {
                self.line(1);
                indent += 1;
            }
            if prev.word == "fallback" && top && self.col == INDENT + "fallback".len() {
                indent += 1;
            }
            let gap = if prev.word.is_empty() {
                pad
            } else {
                prev.before(w)
            };
            if layout != Layout::Inline
                && !top
                && self.pending == 0
                && !prev.unary
                && matches!(prev.word, "&&" | "||" | "+" | "-" | "*" | "/" | "=>")
                && (self.col > WIDTH / 2 || (w == "if" && self.col > WIDTH / 3))
                && self.col + 1 + term_width(&items[i..]) > WIDTH
                && !items
                    .get(i + 1)
                    .is_none_or(|next| matches!(next.first(), ";" | ","))
            {
                self.line(1);
                continued = true;
                indent = depth + 1;
            }
            match x {
                Item::Word(t) => self.put(indent, gap, t),
                Item::Group(g) if top && head == "module" && g.left == "{" => {
                    self.put(indent, gap, "{");
                    self.line(1);
                    self.sequence(&g.items, indent + 1, Layout::Module, false);
                    self.line(1);
                    self.put(indent, false, "}");
                }
                Item::Group(g) => {
                    let mut expanded = g.block && top && matches!(head, "test" | "fn");
                    // Split both value arms together. Avoid dropping a short
                    // final else value onto its own line by itself.
                    if let Some([Item::Word("else"), Item::Group(other)]) = items.get(i + 1..i + 3)
                    {
                        if g.left == "{"
                            && other.left == "{"
                            && (self.col + 7 + g.width + other.width > WIDTH)
                        {
                            expanded = true;
                            wide_else = Some(i + 2);
                        }
                    }
                    if wide_else == Some(i) {
                        expanded = true;
                    }
                    if !g.block
                        && g.left == "("
                        && g.width > 2 * WIDTH / 3
                        && self.col + term_width(&items[i..]) > WIDTH
                    {
                        expanded = true;
                    }
                    self.group(g, indent, gap, expanded)
                }
                Item::Note(..) => unreachable!(),
            }
            note = false;
            last_block = x.is_block();
            prev = prev.followed_by(x.last());
            if body && clause && w == "{" {
                self.line(1);
                clause = false;
                at_start = true;
            }
            if (top || body) && w == ";" {
                self.line(1);
                at_start = true;
                if top {
                    last_import = head == "import";
                    head = "";
                }
            }
            if top && (last_block || (w == "{" && matches!(head, "enum" | "struct" | "module"))) {
                self.line(1);
                head = "";
            }
            if layout == Layout::Fields && w == "," {
                self.line(1);
            }
        }
    }
}

/// Format a structured Clockwing unit or a test file. Successful formatting
/// guarantees the same token spelling and order, including each comment's
/// position relative to the tokens. It does not imply type correctness.
pub fn format_source(source: &str) -> Check<String> {
    let input = pieces(source)?;
    if let Some(first) = input.iter().find_map(|p| match p {
        Piece::Word(w) => Some(*w),
        _ => None,
    }) {
        if !matches!(
            first,
            "fn" | "shared"
                | "type"
                | "const"
                | "struct"
                | "enum"
                | "entry"
                | "test"
                | "module"
                | "import"
        ) {
            return Err("expected a structured .cw unit or a .cwt test file".into());
        }
    }
    let nodes = tree(&mut input.as_slice(), 0, "")?;
    let mut writer = Writer::default();
    writer.sequence(&nodes, 0, Layout::Module, false);
    if !writer.out.is_empty() {
        writer.out.push('\n');
    }
    if writer.out.len() > 65536 {
        return Err("formatted source exceeds 64 KiB".into());
    }
    if pieces(&writer.out)? != input {
        return Err("formatting would change a token or a comment".into());
    }
    Ok(writer.out)
}
