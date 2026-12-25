//! A token stream with source locations. Newlines have no grammatical role.
use super::*;

mod constant;
mod format;
mod modules;
pub use format::format_source;

struct Token<'a> {
    word: &'a str,
    line: usize,
    column: usize,
}
// The expression and statement forms have exactly the same patterns,
// including nominal enum identity, exhaustiveness and optional binding.
enum Arms<T> {
    Labels(Vec<(Pattern, T)>),
    Optional(String, T, T),
}

struct Reader<'a> {
    words: Vec<Token<'a>>,
    index: usize,
    module: Module,
    limits: usize,
}

fn lex(text: &str) -> Check<Vec<Token<'_>>> {
    if text.len() > 65536 {
        return Err("source exceeds 64 KiB".into());
    }
    let mut tokens = vec![];
    for (row, line) in text.lines().enumerate() {
        let mut i = 0;
        while i < line.len() {
            let rest = &line[i..];
            let c = rest.as_bytes()[0];
            if rest.starts_with("//") {
                break;
            }
            if c.is_ascii_whitespace() {
                i += 1;
                continue;
            }
            let n = if c.is_ascii_alphabetic() {
                let n = rest
                    .bytes()
                    .take_while(|x| x.is_ascii_alphanumeric() || *x == b'_')
                    .count();
                if n > 48 {
                    return Err(format!(
                        "line {} column {} — name exceeds 48 characters",
                        row + 1,
                        i + 1
                    ));
                }
                n
            } else if c.is_ascii_digit() {
                rest.bytes().take_while(u8::is_ascii_digit).count()
            } else if !c.is_ascii_graphic() || c == b'_' {
                return Err(format!(
                    "line {} column {} — unexpected character",
                    row + 1,
                    i + 1
                ));
            } else if rest.starts_with("..=") {
                3
            } else if [
                "..", "->", "=>", "==", "!=", "<=", ">=", "&&", "||", "+=", "-=", "*=", "/=", "%=",
            ]
            .iter()
            .any(|op| rest.starts_with(op))
            {
                2
            } else {
                1
            };
            tokens.push(Token {
                word: &rest[..n],
                line: row + 1,
                column: i + 1,
            });
            if tokens.len() > 16384 {
                return Err("source has more than 16,384 tokens".into());
            }
            i += n;
        }
    }
    Ok(tokens)
}

pub(super) fn words(src: &str) -> Check<Vec<&str>> {
    Ok(lex(src)?.into_iter().map(|t| t.word).collect())
}

fn infix(t: &str) -> Option<(u8, Bin)> {
    Some(match t {
        "||" => (1, Bin::Or),
        "&&" => (2, Bin::And),
        "==" => (3, Bin::Eq),
        "!=" => (3, Bin::Ne),
        "<" => (4, Bin::Lt),
        "<=" => (4, Bin::Le),
        ">" => (4, Bin::Gt),
        ">=" => (4, Bin::Ge),
        "+" => (5, Bin::Add),
        "-" => (5, Bin::Sub),
        "*" => (6, Bin::Mul),
        "/" => (6, Bin::Div),
        _ => return None,
    })
}

pub(super) fn program(src: &str) -> Check<Module> {
    let mut m = source(src)?;
    for f in &mut m.functions {
        f.code = flow::lower(std::mem::take(&mut f.code), &f.output, f.line)?;
    }
    Ok(m)
}

/// Preserve source transfers for the reference evaluator. Never execute
/// this tree until the normal front end has checked the expanded call.
pub(super) fn source(src: &str) -> Check<Module> {
    let mut r = Reader {
        words: lex(src)?,
        index: 0,
        module: Module::default(),
        limits: 0,
    };
    r.items().map_err(|why| r.locate(why))?;
    Ok(r.module)
}

fn calls<'a>(m: &Module, text: &'a str) -> Check<Reader<'a>> {
    Ok(Reader {
        words: lex(text)?,
        index: 0,
        module: Module {
            scope: m.scope.clone(),
            constants: m.constants.clone(),
            families: m.families.clone(),
            types: m.types.clone(),
            ..Module::default()
        },
        limits: 0,
    })
}

pub(super) fn answer(m: &Module, text: &str) -> Check<Data> {
    let mut r = calls(m, text)?;
    let v = r.initial(false).map_err(|why| r.locate(why))?;
    if !r.peek().is_empty() {
        return Err(r.locate("unexpected text after proposed return value".into()));
    }
    Ok(v)
}

pub(super) fn invocation(m: &Module, text: &str) -> Check<(String, Vec<Data>)> {
    let mut r = calls(m, text)?;
    let call = r.call().map_err(|why| r.locate(why))?;
    if !r.peek().is_empty() {
        return Err(r.locate("unexpected text after function call".into()));
    }
    Ok(call)
}

pub(super) enum Outcome {
    Value(Data),
    Accept,
    Refuse,
}

pub(super) struct Expectation {
    pub line: usize,
    pub name: String,
    pub args: Vec<Data>,
    pub expected: Outcome,
}

pub(super) fn suite(m: &Module, text: &str) -> Check<Vec<(String, Vec<Expectation>)>> {
    let mut r = calls(m, text)?;
    r.tests().map_err(|why| r.locate(why))
}

impl<'a> Reader<'a> {
    fn call(&mut self) -> Check<(String, Vec<Data>)> {
        let site = self.focus();
        let mut n = self.name()?;
        if self.eat(".") {
            n.push('.');
            n.push_str(&self.name()?);
            if !self.module.scope.public(&n) {
                return Err(site.annotate(1, format!("'{n}' is private or not exported")));
            }
        }
        let name = self.target(n)?;
        self.want("(")?;
        let args = self.list(")", 0)?;
        Ok((
            name,
            args.iter()
                .map(|x| self.literal(x, false))
                .collect::<Check<_>>()?,
        ))
    }
    fn tests(&mut self) -> Check<Vec<(String, Vec<Expectation>)>> {
        let mut names = BTreeSet::new();
        let mut cases = Vec::new();
        let mut count = 0;
        while !self.peek().is_empty() {
            self.want("test")?;
            let label = self.name()?;
            if !names.insert(label.clone()) {
                return Err(format!("duplicate test '{label}'"));
            }
            self.want("{")?;
            let mut steps = Vec::new();
            while !self.eat("}") {
                count += 1;
                if count > 4096 {
                    return Err("more than 4096 expectations".into());
                }
                let line = self.line();
                let outcome = if self.eat("accept") {
                    Some(Outcome::Accept)
                } else if self.eat("refuse") {
                    Some(Outcome::Refuse)
                } else if self.eat("expect") {
                    None
                } else {
                    return Err("expected 'expect', 'accept' or 'refuse'".into());
                };
                let (name, args) = self.call()?;
                let expected = if let Some(outcome) = outcome {
                    outcome
                } else {
                    self.want("==")?;
                    Outcome::Value(self.initial(false)?)
                };
                self.want(";")?;
                steps.push(Expectation {
                    line,
                    name,
                    args,
                    expected,
                });
            }
            if steps.is_empty() {
                return Err(format!("test '{label}' has no expectations"));
            }
            cases.push((label, steps));
        }
        if cases.is_empty() {
            return Err("expected at least one test".into());
        }
        Ok(cases)
    }
    fn locate(&self, why: String) -> String {
        if why.starts_with("line ") {
            return why;
        }
        self.focus().annotate(1, why)
    }
    // Source and call buffers are limited to 64 KiB before lexing.
    fn focus(&self) -> Location {
        if let Some(t) = self.words.get(self.index) {
            Location {
                line: t.line as u32,
                column: t.column as u32,
            }
        } else if let Some(t) = self.words.last() {
            Location {
                line: t.line as u32,
                column: (t.column + t.word.len()) as u32,
            }
        } else {
            Location::default()
        }
    }
    fn line(&self) -> usize {
        self.words.get(self.index).map_or(1, |t| t.line)
    }
    fn peek(&self) -> &'a str {
        self.words.get(self.index).map_or("", |t| t.word)
    }
    fn take(&mut self) -> Check<&'a str> {
        let t = self.peek();
        if t.is_empty() {
            return Err("unexpected end of source".into());
        }
        self.index += 1;
        Ok(t)
    }
    fn eat(&mut self, t: &str) -> bool {
        if self.peek() == t {
            self.index += 1;
            true
        } else {
            false
        }
    }
    fn want(&mut self, t: &str) -> Check<()> {
        if self.eat(t) {
            Ok(())
        } else if self.peek().is_empty() {
            Err(format!("expected '{t}' at end of source"))
        } else {
            Err(format!("expected '{t}', found '{}'", self.peek()))
        }
    }
    fn name(&mut self) -> Check<String> {
        let word = self.peek();
        if word.is_empty()
            || !word.as_bytes()[0].is_ascii_alphabetic()
            || matches!(
                word,
                "if" | "else"
                    | "true"
                    | "false"
                    | "let"
                    | "var"
                    | "state"
                    | "step"
                    | "fn"
                    | "const"
                    | "type"
                    | "enum"
                    | "match"
                    | "struct"
                    | "entry"
                    | "for"
                    | "while"
                    | "loop"
                    | "break"
                    | "continue"
                    | "in"
                    | "return"
                    | "requires"
                    | "ensures"
                    | "assert"
                    | "result"
                    | "after"
                    | "int"
                    | "min"
                    | "max"
                    | "clamp"
                    | "abs"
                    | "len"
                    | "some"
                    | "none"
                    | "get"
                    | "checked_div"
            )
            || Type::from_name(word).is_some()
        {
            return Err(format!("expected a name, found '{word}'"));
        }
        Ok(self.take()?.to_owned())
    }
    // A name in a size argument always denotes a compile-time constant.
    // Reject a local spelling that would have two meanings in f[K](K).
    fn local_name(&mut self) -> Check<String> {
        let at = self.focus();
        let name = self.name()?;
        if self.module.constants.contains_key(&name) {
            return Err(at.annotate(
                1,
                format!(
                    "'{name}' is already a constant or size parameter — use a different local name"
                ),
            ));
        }
        Ok(name)
    }
    fn decl(&mut self) -> Check<String> {
        let at = self.focus();
        let name = self.name()?;
        if self.module.declared(&name) {
            return Err(at.annotate(1, format!("duplicate declaration '{name}'")));
        }
        Ok(name)
    }
    fn duration(&mut self) -> Check<u32> {
        let n = self.nat()?;
        let scale = match self.take()? {
            "us" => 1,
            "ms" => 1000,
            "s" => 1_000_000,
            _ => return Err("time needs a us, ms or s suffix".into()),
        };
        n.checked_mul(scale)
            .filter(|x| *x != 0)
            .ok_or("duration must be 1 to 4,294,967,295 us".into())
    }
    fn ty(&mut self, depth: usize) -> Check<Type> {
        let mut ty = self.base_type(depth)?;
        while self.eat("?") {
            ty = Type::Optional(Box::new(ty)).bounded()?;
        }
        Ok(ty)
    }
    fn base_type(&mut self, depth: usize) -> Check<Type> {
        if depth >= 8 {
            return Err("type exceeds eight levels".into());
        }
        if self.eat("[") {
            let t = self.ty(depth + 1)?;
            self.want(";")?;
            let n = self.nat()? as usize;
            if n == 0 || n > MAX_AGGREGATE {
                return Err("array length must be 1 to 128".into());
            }
            self.want("]")?;
            return Type::Array(n, Box::new(t)).bounded();
        }
        if self.eat("int") {
            self.want("[")?;
            let a = self.signed()?;
            self.want("..=")?;
            let b = self.signed()?;
            self.want("]")?;
            return Ok(Type::Scalar(Ty::int(a.into(), b.into())?));
        }
        let at = self.focus();
        let n = self.take()?;
        if let Some(t) = Type::from_name(n) {
            return Ok(t);
        }
        self.module
            .types
            .get(n)
            .cloned()
            .ok_or_else(|| at.annotate(1, format!("unknown type '{n}'")))
    }
    fn typed_names(&mut self, end: &str) -> Check<Vec<(String, Type)>> {
        let mut fields = vec![];
        let mut names = BTreeSet::new();
        let mut size = 0;
        while !self.eat(end) {
            let at = self.focus();
            let name = if end == ")" {
                self.local_name()?
            } else {
                self.name()?
            };
            if !names.insert(name.clone()) {
                return Err(at.annotate(1, format!("duplicate parameter or field '{name}'")));
            }
            self.want(":")?;
            let t = self.ty(0)?;
            size += t.size();
            if size > MAX_AGGREGATE {
                return Err("too many scalar fields".into());
            }
            fields.push((name, t));
            if !self.eat(",") {
                self.want(end)?;
                break;
            }
        }
        Ok(fields)
    }
    fn items(&mut self) -> Check<()> {
        let mut count = 0;
        while !self.peek().is_empty() {
            count += 1;
            if count > 128 {
                return Err("module exceeds 128 top-level declarations".into());
            }
            let line = self.line();
            match self.take()? {
                "type" => {
                    let n = self.decl()?;
                    self.want("=")?;
                    let t = self.ty(0)?;
                    self.want(";")?;
                    self.module.types.insert(n, t);
                }
                "const" => {
                    let n = self.decl()?;
                    let ty = if self.eat(":") {
                        Some(self.ty(0)?)
                    } else {
                        None
                    };
                    self.want("=")?;
                    let pos = self.focus();
                    let v = self.initial(true)?;
                    if let Some(t) = ty {
                        t.accepts(&v)
                            .map_err(|why| pos.annotate(line, format!("constant '{n}' — {why}")))?
                    }
                    self.want(";")?;
                    self.module
                        .constant_at
                        .insert(n.clone(), self.module.functions.len());
                    self.module.constants.insert(n, v);
                }
                "enum" => {
                    let name = self.decl()?;
                    self.want("{")?;
                    let mut cases = vec![];
                    let mut payloads = vec![];
                    while !self.eat("}") {
                        let label = self.name()?;
                        if cases.contains(&label) {
                            return Err(format!("duplicate case '{label}' in {name}"));
                        }
                        if self.eat("(") {
                            let ty = self.ty(0)?;
                            self.want(")")?;
                            payloads.push((cases.len(), ty));
                        }
                        cases.push(label);
                        if !self.eat(",") {
                            self.want("}")?;
                            break;
                        }
                    }
                    if !(1..=32).contains(&cases.len()) {
                        return Err("enum needs 1 to 32 cases".into());
                    }
                    let e = Enumeration {
                        id: self.module.types.len(),
                        name: name.clone(),
                        cases,
                        payloads,
                    };
                    self.module
                        .types
                        .insert(name, Type::Enum(std::rc::Rc::new(e)).bounded()?);
                }
                "struct" => {
                    let n = self.decl()?;
                    self.want("{")?;
                    let fields = self.typed_names("}")?;
                    let ty = Type::Record(n.clone(), fields).bounded()?;
                    self.module.types.insert(n, ty);
                }
                "module" => self.library()?,
                "import" => self.import_function()?,
                "export" => return Err("'export fn' is only valid inside a module".into()),
                "fn" => self.definition(line, None, false)?,
                "shared" => {
                    self.want("fn")?;
                    self.definition(line, None, true)?;
                }
                "entry" => {
                    let base = self.name()?;
                    let name = self.target(base)?;
                    let (release, period) = if self.eat("every") {
                        (Release::Every, Some(self.duration()?))
                    } else if self.eat("sporadic") {
                        (Release::Sporadic, Some(self.duration()?))
                    } else {
                        (Release::Call, None)
                    };
                    self.want("deadline")?;
                    let deadline = self.duration()?;
                    let separation = period.unwrap_or(deadline);
                    if deadline > separation {
                        return Err("deadline exceeds the period or minimum separation".into());
                    }
                    let fresh = if self.eat("fresh") {
                        self.duration()?
                    } else {
                        deadline
                    };
                    self.want("fallback")?;
                    let fallback = self.initial(true)?;
                    self.want(";")?;
                    self.module.entry = Some(Entry {
                        line,
                        name,
                        release,
                        separation,
                        deadline,
                        fresh,
                        fallback,
                    });
                    if !self.peek().is_empty() {
                        return Err("entry must be the last declaration".into());
                    }
                }
                "pub" => return Err("declare a function with 'fn' and bind it with 'entry'".into()),
                other => {
                    return Err(format!(
                        "expected a type, const, struct, enum, module, import, fn or entry, found '{other}'"
                    ))
                }
            }
            self.module
                .through
                .resize(self.module.functions.len(), self.index);
        }
        if self.module.functions.is_empty() {
            return Err("the module needs a function".into());
        }
        Ok(())
    }
    // Resolve only the static qualifier of a function call. Ordinary
    // indexing is parsed by member() and can have a dynamic operand.
    fn target(&mut self, base: String) -> Check<String> {
        let base = self.module.scope.resolve(base);
        let bounds = self.module.families.get(&base).copied();
        if !self.eat("[") {
            if let Some((lo, hi)) = bounds {
                return Err(format!(
                    "'{base}' needs a size from {lo} to {hi} — use {base}[{lo}](...)"
                ));
            }
            return Ok(base);
        }
        let (lo, hi) = bounds.ok_or_else(|| format!("'{base}' is not an earlier size family"))?;
        let size = self.nat()?;
        self.want("]")?;
        if !(lo..=hi).contains(&size) {
            return Err(format!(
                "{base}[{size}] is outside the declared sizes {lo}..={hi}"
            ));
        }
        Ok(format!("{base}[{size}]"))
    }
    fn definition(&mut self, line: usize, owner: Option<&str>, shared: bool) -> Check<()> {
        let local = self.decl()?;
        let base = owner.map_or_else(|| local.clone(), |m| format!("{m}.{local}"));
        if !self.eat("[") {
            self.capacity(1)?;
            let f = self.function(line, base, None, shared)?;
            self.module.functions.push(f);
            return Ok(());
        }
        let key = self.decl()?;
        if key == local {
            return Err("a size parameter cannot have the name of its function".into());
        }
        self.want("in")?;
        let lo = self.nat()?;
        self.want("..=")?;
        let hi = self.nat()?;
        self.want("]")?;
        if lo == 0 || lo > hi || hi > 128 || hi - lo >= 32 {
            return Err("declare 1 to 32 consecutive sizes between 1 and 128".into());
        }
        self.capacity((hi - lo + 1) as usize)?;
        // Re-read the same token span under a temporary constant. No
        // text is substituted. Keep the binder as an immutable local in
        // guards, postconditions and the body of this member alone.
        let start = self.index;
        let mut end = None;
        for n in lo..=hi {
            self.index = start;
            self.module
                .constants
                .insert(key.clone(), Data::int(n as i32));
            let name = format!("{base}[{n}]");
            let f = self
                .function(line, name, Some((key.clone(), n)), shared)
                .map_err(|why| self.locate(format!("{base}[{n}] — {why}")))?;
            self.module.constants.remove(&key);
            if end.is_some_and(|at| at != self.index) {
                return Err("function boundary depends on its size".into());
            }
            end = Some(self.index);
            self.module.functions.push(f);
        }
        self.module.families.insert(base, (lo, hi));
        Ok(())
    }
    fn capacity(&self, n: usize) -> Check<()> {
        if self.module.functions.len() + n > 128 {
            return Err("more than 128 functions after size expansion".into());
        }
        Ok(())
    }
    fn function(
        &mut self,
        line: usize,
        name: String,
        size: Option<(String, u32)>,
        shared: bool,
    ) -> Check<Function> {
        self.want("(")?;
        let params = self.typed_names(")")?;
        self.want("->")?;
        let output = self.ty(0)?;
        let budget = if self.eat("budget") {
            let n = self.nat()? as usize;
            self.want("ops")?;
            Some(n)
        } else {
            None
        };
        let history = if self.eat("history") {
            let at = self.focus();
            let n = self.nat()? as usize;
            if n > STATES {
                return Err(at.annotate(
                    line,
                    format!("history must be between 0 and {STATES} earlier calls"),
                ));
            }
            Some(n)
        } else {
            None
        };
        let (mut requires, mut ensures) = (vec![], vec![]);
        while self.eat("requires") {
            requires.push(self.braced(0)?)
        }
        while self.eat("ensures") {
            ensures.push(self.braced(0)?)
        }
        self.want("{")?;
        let mut cells = vec![];
        while self.peek() == "state" {
            let at = self.line();
            self.take()?;
            let n = self.local_name()?;
            self.want(":")?;
            let t = self.ty(0)?;
            self.want("=")?;
            let pos = self.focus();
            let init = self.initial(true)?;
            self.want(";")?;
            t.accepts(&init)
                .map_err(|why| pos.annotate(at, format!("initial value of '{n}' — {why}")))?;
            cells.push((n, t, init, at));
        }
        let mut invariants = vec![];
        // Contextual so an existing binding named invariant stays legal.
        while self.peek() == "invariant"
            && self
                .words
                .get(self.index + 1)
                .is_some_and(|t| t.word == "{")
        {
            if cells.is_empty() {
                return Err(self.focus().annotate(
                    self.line(),
                    "a state invariant needs local state".to_owned(),
                ));
            }
            self.take()?;
            invariants.push(self.braced(0)?);
        }
        let code = self.statements(0)?;
        if shared && !cells.is_empty() {
            return Err(format!("line {line} — a shared function cannot own state"));
        }
        Ok(Function {
            name,
            shared,
            size,
            params,
            output,
            budget,
            history,
            requires,
            ensures,
            invariants,
            cells,
            code,
            line,
        })
    }
    fn braced(&mut self, d: usize) -> Check<Expr> {
        self.want("{")?;
        let e = self.expr(0, d + 1)?;
        self.want("}")?;
        Ok(e)
    }
    fn body(&mut self, d: usize) -> Check<Vec<Line>> {
        self.want("{")?;
        self.statements(d + 1)
    }
    fn statements(&mut self, d: usize) -> Check<Vec<Line>> {
        if d > 16 {
            return Err("block nesting exceeds 16".into());
        }
        let mut body = vec![];
        while !self.eat("}") {
            if self.peek().is_empty() {
                return Err("expected '}' to close the block at end of source".into());
            }
            let line = self.line();
            let action = match self.peek() {
                "let" | "var" => {
                    let writable = self.take()? == "var";
                    let n = self.local_name()?;
                    let t = if self.eat(":") {
                        Some(self.ty(0)?)
                    } else {
                        None
                    };
                    self.want("=")?;
                    let stateful = self.eat("step");
                    let e = self.expr(0, 0)?;
                    // Contextual after a direct step. No existing identifier is reserved.
                    let restart = if stateful && self.eat("restart") {
                        self.want("if")?;
                        Some(Box::new(self.expr(0, 0)?))
                    } else {
                        None
                    };
                    self.want(";")?;
                    if stateful {
                        if writable || d != 0 {
                            return Err(
                                "use 'let name = step f(...);' at the top level of the function"
                                    .into(),
                            );
                        }
                        let Node::Call(callee, args) = e.node else {
                            return Err("step expects one direct call".into());
                        };
                        Action::Step(n, t, callee, args, restart)
                    } else {
                        Action::Bind(n, writable, t, e)
                    }
                }
                "if" => self.branch(d)?,
                "match" => {
                    let (key, arms) = self.alternatives(0, |reader| reader.body(d))?;
                    match arms {
                        Arms::Labels(labels) => Action::Match(key, labels),
                        Arms::Optional(k, yes, no) => Action::Unpack(key, k, yes, no),
                    }
                }
                "for" => {
                    self.take()?;
                    let n = self.local_name()?;
                    self.want("in")?;
                    let from = self.expr(0, 0)?;
                    let end = if self.eat("..") {
                        Some(self.expr(0, 0)?)
                    } else {
                        None
                    };
                    Action::For(n, from, end, self.body(d)?)
                }
                "assert" => {
                    self.take()?;
                    let e = self.expr(0, 0)?;
                    self.want(";")?;
                    Action::Check(e)
                }
                "break" | "continue" => {
                    let stop = self.take()? == "break";
                    self.want(";")?;
                    if !matches!(self.peek(), "}" | "") {
                        return Err("unreachable statements after a loop transfer".into());
                    }
                    Action::Jump(stop)
                }
                "return" => {
                    self.take()?;
                    let e = self.expr(0, 0)?;
                    self.want(";")?;
                    if !matches!(self.peek(), "}" | "") {
                        return Err("unreachable statements after return".into());
                    }
                    Action::Return(e)
                }
                "while" => {
                    self.take()?;
                    let test = self.expr(0, 0)?;
                    if !self.eat("limit") {
                        return Err("unbounded loop — add 'limit N' before the body".into());
                    }
                    let n = self.nat()? as usize;
                    if !(1..=MAX_REPEAT).contains(&n) {
                        return Err("while limit must be a constant from 1 to 128".into());
                    }
                    Action::While(test, n, self.body(d)?)
                }
                "loop" => {
                    return Err(
                        "unbounded loop — use for over an array or a bounded half-open range"
                            .into(),
                    )
                }
                "state" => return Err("state must be declared at function start".into()),
                _ => {
                    let n = self.name()?;
                    let mut path = vec![];
                    while let Some(m) = self.member(0)? {
                        path.push(m);
                        if path.len() > 8 {
                            return Err("assignment path exceeds eight levels".into());
                        }
                    }
                    let op = match self.take()? {
                        "=" => None,
                        "+=" => Some(Update::Binary(Bin::Add)),
                        "-=" => Some(Update::Binary(Bin::Sub)),
                        "*=" => Some(Update::Binary(Bin::Mul)),
                        "/=" => Some(Update::Binary(Bin::Div)),
                        "%=" => Some(Update::Remainder),
                        _ => return Err("expected assignment or an explicit return".into()),
                    };
                    let e = self.expr(0, 0)?;
                    self.want(";")?;
                    Action::Set(n, path, op, e)
                }
            };
            body.push(Line { line, action });
        }
        Ok(body)
    }
    fn branch(&mut self, d: usize) -> Check<Action> {
        if d > 16 {
            return Err("block nesting exceeds 16".into());
        }
        self.want("if")?;
        let c = self.expr(0, 0)?;
        let a = self.body(d)?;
        let b = if self.eat("else") {
            if self.peek() == "if" {
                vec![Line {
                    line: self.line(),
                    action: self.branch(d + 1)?,
                }]
            } else {
                self.body(d)?
            }
        } else {
            vec![]
        };
        Ok(Action::If(c, a, b))
    }
    fn member(&mut self, d: usize) -> Check<Option<Member>> {
        if self.eat(".") {
            return Ok(Some(Member::Field(self.name()?)));
        }
        if self.eat("[") {
            let i = self.expr(0, d + 1)?;
            self.want("]")?;
            return Ok(Some(Member::Index(i)));
        }
        Ok(None)
    }
    fn list(&mut self, end: &str, d: usize) -> Check<Vec<Expr>> {
        let mut terms = vec![];
        while !self.eat(end) {
            terms.push(self.expr(0, d + 1)?);
            if terms.len() > MAX_AGGREGATE {
                return Err("too many arguments".into());
            }
            if !self.eat(",") {
                self.want(end)?;
                break;
            }
        }
        Ok(terms)
    }
    fn case(&mut self, ty: &str) -> Check<(std::rc::Rc<Enumeration>, usize)> {
        self.want(".")?;
        let at = self.focus();
        let label = self.name()?;
        let Some(Type::Enum(e)) = self.module.types.get(ty) else {
            return Err(format!("expected an enum name, found '{ty}'"));
        };
        let idx = e.cases.iter().position(|k| k == &label).ok_or_else(|| {
            at.annotate(
                1,
                format!(
                    "unknown case '{ty}.{label}' — expected one of {}",
                    e.cases.join(", ")
                ),
            )
        })?;
        Ok((e.clone(), idx))
    }

    fn alternatives<T>(
        &mut self,
        depth: usize,
        read: impl Fn(&mut Self) -> Check<T>,
    ) -> Check<(Expr, Arms<T>)> {
        let at = self.focus();
        self.want("match")?;
        let x = self.expr(0, depth)?;
        self.want("{")?;
        if matches!(self.peek(), "some" | "none") {
            let (mut value, mut empty) = (None, None);
            while !self.eat("}") {
                match self.take()? {
                    "some" if value.is_none() => {
                        self.want("(")?;
                        let name = self.local_name()?;
                        self.want(")")?;
                        self.want("=>")?;
                        value = Some((name, read(self)?));
                    }
                    "none" if empty.is_none() => {
                        self.want("=>")?;
                        empty = Some(read(self)?);
                    }
                    _ => {
                        return Err("optional match expects one some(name) and one none arm".into())
                    }
                }
                if !self.eat(",") {
                    self.want("}")?;
                    break;
                }
            }
            let (name, yes) = value.ok_or_else(|| {
                at.annotate(1, "non-exhaustive match — missing some(name)".into())
            })?;
            let no = empty
                .ok_or_else(|| at.annotate(1, "non-exhaustive match — missing none".into()))?;
            return Ok((x, Arms::Optional(name, yes, no)));
        }
        let mut arms: Vec<(Pattern, T)> = vec![];
        let mut count = 0;
        let mut enum_name = String::new();
        while !self.eat("}") {
            let arm = self.focus();
            let name = self.name()?;
            let (e, index) = self.case(&name)?;
            let case = e.case(index);
            enum_name = name;
            if arms.first().is_some_and(|(t, _)| t.label.tag != case.tag) {
                return Err(arm.annotate(1, "match must use one enum".into()));
            }
            if arms.iter().any(|(t, _)| t.label == case) {
                return Err(arm.annotate(1, "duplicate case in match".into()));
            }
            count = e.cases.len();
            let binder = if e.argument(index).is_some() {
                if !self.eat("(") {
                    return Err(arm.annotate(
                        1,
                        format!(
                            "bind the value of {}.{} with a pattern like {}.{}(x)",
                            e.name, e.cases[index], e.name, e.cases[index]
                        ),
                    ));
                }
                let name = self.local_name()?;
                self.want(")")?;
                Some(name)
            } else {
                if self.peek() == "(" {
                    return Err(
                        arm.annotate(1, format!("{}.{} has no payload", e.name, e.cases[index]))
                    );
                }
                None
            };
            self.want("=>")?;
            arms.push((
                Pattern {
                    label: case,
                    binder,
                },
                read(self)?,
            ));
            if !self.eat(",") {
                self.want("}")?;
                break;
            }
        }
        if arms.is_empty() || arms.len() != count {
            let mut msg = format!(
                "non-exhaustive match — covered {} of {count} cases",
                arms.len()
            );
            if let Some(Type::Enum(e)) = self.module.types.get(&enum_name) {
                let missing = e
                    .cases
                    .iter()
                    .enumerate()
                    .filter(|(i, _)| !arms.iter().any(|(t, _)| t.label == e.case(*i)))
                    .map(|(_, label)| format!("{enum_name}.{label}"))
                    .collect::<Vec<_>>();
                msg.push_str(&format!(" — missing {}", missing.join(", ")));
            }
            return Err(at.annotate(1, msg));
        }
        Ok((x, Arms::Labels(arms)))
    }

    fn expr(&mut self, min: u8, d: usize) -> Check<Expr> {
        if d > MAX_DEPTH {
            return Err("expression nesting exceeds 32".into());
        }
        self.limits += 1;
        if self.limits > 8192 {
            return Err("too many expressions".into());
        }
        let line = self.line();
        let mut focus = self.focus();
        let word = self.peek();
        let left = match word {
            // Recognize a binder only before 'name in'. A call to an
            // ordinary helper named fold, map, all, any or sum stays a call.
            "all" | "any" | "sum" | "map" | "fold"
                if self
                    .words
                    .get(self.index + 2)
                    .is_some_and(|t| t.word == "in") =>
            {
                let kind = self.take()?;
                let n = self.local_name()?;
                self.want("in")?;
                let x = self.expr(0, d + 1)?;
                let end = if self.eat("..") {
                    Some(Box::new(self.expr(0, d + 1)?))
                } else {
                    None
                };
                if kind == "fold" {
                    self.want("with")?;
                    let name = self.local_name()?;
                    self.want(":")?;
                    let ty = self.ty(0)?;
                    self.want("=")?;
                    let seed = self.expr(0, d + 1)?;
                    Node::Fold(Box::new(Fold {
                        item: n,
                        start: x,
                        end: end.map(|x| *x),
                        name,
                        ty,
                        seed,
                        body: self.braced(d)?,
                    }))
                } else {
                    let x = Box::new(x);
                    let body = Box::new(self.braced(d)?);
                    if kind == "map" {
                        Node::Map(n, x, end, body)
                    } else {
                        let op = match kind {
                            "all" => Bin::And,
                            "any" => Bin::Or,
                            _ => Bin::Add,
                        };
                        Node::Reduce(op, n, x, end, body)
                    }
                }
            }
            "match" => {
                let (x, arms) = self.alternatives(d + 1, |reader| reader.expr(0, d + 1))?;
                match arms {
                    Arms::Labels(ys) => Node::Match(Box::new(x), ys),
                    Arms::Optional(k, a, b) => {
                        Node::Unpack(Box::new(x), k, Box::new(a), Box::new(b))
                    }
                }
            }
            "none" => {
                self.take()?;
                self.want("(")?;
                let payload = self.ty(0)?;
                self.want(")")?;
                let option = Type::Optional(Box::new(payload)).bounded()?;
                Node::Const(option.zero())
            }
            "true" | "false" => {
                self.take()?;
                Node::Const(Data::bool(word == "true"))
            }
            "!" => {
                self.take()?;
                Node::Not(Box::new(self.expr(7, d + 1)?))
            }
            "-" if !self
                .words
                .get(self.index + 1)
                .is_some_and(|t| t.word.as_bytes()[0].is_ascii_digit()) =>
            {
                self.take()?;
                Node::Neg(Box::new(self.expr(7, d + 1)?))
            }
            "-" => Node::Const(Data::int(self.signed_literal()?)),
            "(" => {
                self.take()?;
                let x = self.expr(0, d + 1)?;
                self.want(")")?;
                focus = x.focus;
                x.node
            }
            "[" => {
                self.take()?;
                let x = self.expr(0, d + 1)?;
                if self.eat(";") {
                    let n = self.nat()? as usize;
                    self.want("]")?;
                    Node::Repeat(Box::new(x), n)
                } else {
                    let mut xs = vec![x];
                    if self.eat(",") {
                        xs.extend(self.list("]", d + 1)?)
                    } else {
                        self.want("]")?
                    }
                    Node::Array(xs)
                }
            }
            "if" => {
                self.take()?;
                let c = self.expr(0, d + 1)?;
                let a = self.braced(d)?;
                self.want("else")?;
                let b = self.braced(d)?;
                Node::Choice(Box::new(c), Box::new(a), Box::new(b))
            }
            w if w.as_bytes().first().is_some_and(u8::is_ascii_digit) => {
                Node::Const(Data::int(self.signed_literal()?))
            }
            _ => {
                let name = if matches!(
                    word,
                    "min"
                        | "max"
                        | "clamp"
                        | "abs"
                        | "len"
                        | "result"
                        | "after"
                        | "some"
                        | "get"
                        | "checked_div"
                ) {
                    self.take()?.to_owned()
                } else {
                    self.name()?
                };
                let sized = self.qualified();
                if sized || self.peek() == "(" {
                    let name = self.target(name)?;
                    self.want("(")?;
                    Node::Call(name, self.list(")", d)?)
                } else if matches!(self.module.types.get(&name), Some(Type::Enum(_)))
                    && self.peek() == "."
                {
                    let (e, index) = self.case(&name)?;
                    if let Some(t) = e.argument(index) {
                        if !self.eat("(") {
                            return Err(format!(
                                "{}.{} requires a value of type {}",
                                name,
                                e.cases[index],
                                t.spelling()
                            ));
                        }
                        let x = self.expr(0, d + 1)?;
                        self.want(")")?;
                        Node::Inject(e, index, Box::new(x))
                    } else {
                        if self.peek() == "(" {
                            return Err(format!("{}.{} has no payload", name, e.cases[index]));
                        }
                        Node::Const(e.construct(index, None)?)
                    }
                } else if matches!(self.module.types.get(&name), Some(Type::Record(..)))
                    && self.eat("{")
                {
                    let mut fields = vec![];
                    while !self.eat("}") {
                        let field = self.focus();
                        let key = self.name()?;
                        let v = if self.eat(":") {
                            self.expr(0, d + 1)?
                        } else {
                            Expr::new(line, Node::Name(key.clone()))?.focused(field)
                        };
                        fields.push((key, v));
                        if fields.len() > MAX_AGGREGATE {
                            return Err("too many record fields".into());
                        }
                        if !self.eat(",") {
                            self.want("}")?;
                            break;
                        }
                    }
                    Node::Record(name, fields)
                } else {
                    Node::Name(name)
                }
            }
        };
        let mut x = Expr::new(line, left)?.focused(focus);
        loop {
            let op_site = self.focus();
            if let Some(m) = self.member(d)? {
                x = Expr::new(line, Node::Access(Box::new(x), Box::new(m)))?.focused(op_site);
                continue;
            }
            if min <= 6 && self.eat("%") {
                let y = self.expr(7, d + 1)?;
                x = Expr::new(line, Node::Remainder(Box::new(x), Box::new(y)))?.focused(op_site);
                continue;
            }
            let Some((rank, op)) = infix(self.peek()) else {
                break;
            };
            if rank < min {
                break;
            }
            self.take()?;
            let y = self.expr(rank + 1, d + 1)?;
            x = Expr::new(line, Node::Binary(op, Box::new(x), Box::new(y)))?.focused(op_site);
        }
        Ok(x)
    }
    fn initial(&mut self, fold: bool) -> Check<Data> {
        let x = self.expr(0, 0)?;
        self.literal(&x, fold)
    }
    fn literal(&self, x: &Expr, fold: bool) -> Check<Data> {
        match &x.node {
            Node::Const(v) => Ok(v.clone()),
            Node::Inject(e, i, x) => e.construct(*i, Some(self.literal(x, fold)?)),
            Node::Call(n, args) if n == "some" && args.len() == 1 => {
                Data::optional(Atom::literal(1, true), self.literal(&args[0], fold)?)
            }
            Node::Name(n) => self
                .module
                .constants
                .get(n)
                .cloned()
                .ok_or_else(|| format!("expected a literal or constant, found '{n}'")),
            Node::Array(xs) => Data::array(
                xs.iter()
                    .map(|x| self.literal(x, fold))
                    .collect::<Check<_>>()?,
            ),
            Node::Repeat(x, n) => self.literal(x, fold)?.repeat(*n),
            Node::Record(name, items) => Data::record(
                &self.module.types[name],
                items
                    .iter()
                    .map(|(k, x)| Ok((k.clone(), self.literal(x, fold)?)))
                    .collect::<Check<_>>()?,
            ),
            _ if fold => self.arithmetic(x).map(Data::int),
            _ => Err("expected a literal, constant, array or record initializer".into()),
        }
    }
}
