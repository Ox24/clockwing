//! Evaluate a function without an activation policy, clock, profile or
//! hardware. Calls with the same name retain that instance's private state.
use super::*;
mod simulation;
pub use simulation::{simulate, Simulation};

fn show(t: &Type, values: &mut impl Iterator<Item = i32>) -> String {
    render(t, values, false)
}

fn render(t: &Type, values: &mut impl Iterator<Item = i32>, literal: bool) -> String {
    match t {
        Type::Enum(e) => {
            let code = values.next().expect("checked enum result") as usize;
            let mut shown = format!(
                "{}.{}",
                e.name,
                e.cases.get(code).map_or("?", String::as_str)
            );
            for (i, t) in &e.payloads {
                let item = render(t, values, literal);
                if code == *i {
                    shown.push('(');
                    shown.push_str(&item);
                    shown.push(')');
                }
            }
            shown
        }
        Type::Scalar(ty) => {
            let v = values
                .next()
                .expect("the output shape is checked at compile time");
            if ty.bit {
                (v != 0).to_string()
            } else {
                v.to_string()
            }
        }
        Type::Optional(t) => {
            let present = values.next().expect("checked option tag") != 0;
            let x = render(t, values, literal);
            if present {
                format!("some({x})")
            } else if literal {
                format!("none({})", t.spelling())
            } else {
                "none".into()
            }
        }
        Type::Array(n, x) => format!(
            "[{}]",
            (0..*n)
                .map(|_| render(x, values, literal))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        Type::Record(name, fields) => format!(
            "{name} {{ {} }}",
            fields
                .iter()
                .map(|(k, t)| format!("{k}: {}", render(t, values, literal)))
                .collect::<Vec<_>>()
                .join(", ")
        ),
    }
}

struct Reply<'a> {
    output: &'a Type,
    fault: Fault,
    values: Vec<i32>,
}

impl Reply<'_> {
    fn display(&self) -> String {
        if self.fault == Fault::Ok {
            show(self.output, &mut self.values.iter().copied())
        } else {
            format!("{:?}", self.fault)
        }
    }
    fn check(&self, want: &parse::Outcome) -> Check<()> {
        use parse::Outcome;
        let value = match want {
            Outcome::Accept if self.fault == Fault::Ok => return Ok(()),
            Outcome::Accept => {
                return Err(format!(
                    "expected a successful call, got {}",
                    self.display()
                ))
            }
            Outcome::Refuse if self.fault == Fault::Precondition => return Ok(()),
            Outcome::Refuse => {
                return Err(format!(
                    "expected a refused precondition, got {}",
                    self.display()
                ))
            }
            Outcome::Value(value) => value,
        };
        self.output
            .accepts(value)
            .map_err(|why| format!("invalid expected value — {why}"))?;
        let expected = value
            .atoms()
            .into_iter()
            .map(Atom::number)
            .collect::<Check<Vec<_>>>()?;
        if self.fault != Fault::Ok
            || !same(
                self.output,
                &mut self.values.iter().copied(),
                &mut expected.iter().copied(),
            )
        {
            return Err(format!(
                "expected {}, got {}",
                show(self.output, &mut expected.into_iter()),
                self.display()
            ));
        }
        Ok(())
    }
}

// Compare typed values. A payload under an absent tag is not observable
// by a source expression. The raw ABI tests compare all 128 output bytes.
fn same(
    shape: &Type,
    a: &mut impl Iterator<Item = i32>,
    b: &mut impl Iterator<Item = i32>,
) -> bool {
    match shape {
        Type::Scalar(_) => a.next() == b.next(),
        Type::Enum(e) => {
            let code = a.next();
            let mut equal = code == b.next();
            for (i, t) in &e.payloads {
                let payload = same(t, a, b);
                if code == Some(*i as i32) {
                    equal &= payload;
                }
            }
            equal
        }
        Type::Record(_, fields) => fields.iter().fold(true, |eq, (_, t)| same(t, a, b) & eq),
        Type::Array(n, t) => (0..*n).fold(true, |eq, _| same(t, a, b) & eq),
        Type::Optional(t) => {
            let tag = a.next();
            let other = b.next();
            // Always consume the payload, even when comparing two absent
            // values which themselves contain options with different tags.
            let payload = same(t, a, b);
            tag == other && (tag == Some(0) || payload)
        }
    }
}

type Machines = BTreeMap<String, (Program, Machine)>;

fn invoke<'a>(
    module: &'a Module,
    machines: &mut Machines,
    source: &mut interpret::Session,
    name: String,
    args: Vec<Data>,
) -> Check<Reply<'a>> {
    let function = module
        .functions
        .iter()
        .find(|f| f.name == name)
        .ok_or_else(|| format!("no function named '{name}'"))?;
    let data = arguments(function, &args)?;
    if !machines.contains_key(&name) {
        // A functional test uses zero elapsed time. The internal sentinel
        // values here are never used for admission, scheduling or proof.
        let plain = Entry {
            line: function.line,
            name: name.clone(),
            release: Release::Call,
            separation: 1,
            deadline: 1,
            fresh: 1,
            fallback: function.output.zero(),
        };
        let entry = module
            .entry
            .as_ref()
            .filter(|e| e.name == name)
            .unwrap_or(&plain);
        let p = lower::expand(module, entry)?;
        let m = Machine::new(&p.task(0));
        machines.insert(name.clone(), (p, m));
    }
    let (p, m) = machines.get_mut(&name).unwrap();
    let image = p.image(&data)?;
    let task = p.task(0);
    let frame = m.prepare(&task, &image, Stamp::default()).finish(0);
    let fault = frame.fault;
    let values: Vec<i32> = p
        .outputs
        .iter()
        .map(|(_, q)| q.read(frame.output))
        .collect();
    source.compare(&name, &args, (p, m), fault, &values)?;
    Ok(Reply {
        output: &function.output,
        values,
        fault,
    })
}

pub(super) fn arguments(function: &Function, args: &[Data]) -> Check<Vec<i32>> {
    let name = &function.name;
    if function.params.len() != args.len() {
        return Err(format!(
            "'{name}' expects {} arguments",
            function.params.len()
        ));
    }
    for ((n, t), v) in function.params.iter().zip(args) {
        t.accepts(v)
            .map_err(|why| format!("argument {n} — {why}"))?
    }
    args.iter()
        .flat_map(Data::atoms)
        .map(Atom::number)
        .collect()
}

mod regression;
pub(crate) use regression::reproduce;
pub use regression::{failing_test, FailingTest};

// Distinguish an error in the user's call text from a source location
// inside the function being called. Call indices are one-based.
fn request<'m>(
    module: &'m Module,
    machines: &mut Machines,
    interpreter: &mut interpret::Session,
    index: usize,
    text: &str,
) -> Check<(String, Reply<'m>)> {
    let at = |why: String| format!("call {index} — {why}");
    let (name, args) = parse::invocation(module, text).map_err(at)?;
    let reply = invoke(module, machines, interpreter, name.clone(), args).map_err(|why| {
        if why.starts_with("line ") {
            why
        } else {
            at(why)
        }
    })?;
    Ok((name, reply))
}

pub fn evaluate(src: &str, expressions: &[String]) -> Check<String> {
    if expressions.is_empty() || expressions.len() > 4096 {
        return Err("expected 1 to 4,096 calls, for example 'sum([2, 4, 6])'".into());
    }
    let module = parse::program(src)?;
    let mut replies = vec![];
    let mut machines = Machines::new();
    let mut interpreter = interpret::Session::new(src, None)?;
    for (i, expr) in expressions.iter().enumerate() {
        let (name, reply) = request(&module, &mut machines, &mut interpreter, i + 1, expr)?;
        if reply.fault != Fault::Ok {
            return Err(format!(
                "call {} to {name} failed: {:?}",
                replies.len() + 1,
                reply.fault
            ));
        }
        replies.push(reply.display());
    }
    Ok(replies.join("\n"))
}

/// Inspect selected source paths and compare all calls with the compiled
/// register machine. A modeled assertion or refusal is a trace event.
/// Disagreement between the interpreters is an error.
pub fn trace_calls(src: &str, expressions: &[String], frames: bool) -> Check<String> {
    trace_source(
        src,
        expressions,
        frames,
        crate::project::SourceMap::default(),
    )
}

pub(crate) fn trace_source(
    src: &str,
    expressions: &[String],
    frames: bool,
    files: crate::project::SourceMap,
) -> Check<String> {
    if expressions.is_empty() || expressions.len() > 4096 {
        return Err("expected 1 to 4,096 calls".into());
    }
    let module = parse::program(src)?;
    let mut machines = Machines::new();
    let mut interpreter = interpret::Session::new(src, Some(frames))?;
    interpreter.with_files(files);
    for (i, expr) in expressions.iter().enumerate() {
        request(&module, &mut machines, &mut interpreter, i + 1, expr)?;
    }
    let rows = interpreter.text();
    if frames {
        Ok(rows)
    } else {
        Ok(format!(
            "{rows}\nSource and register machine agree on {} call{}. No timing claim.",
            expressions.len(),
            if expressions.len() == 1 { "" } else { "s" }
        ))
    }
}

/// Preserve the complete existing buffer, including comments. Parse the
/// combined test file before the editor applies a change. Calls are executed
/// only on request, so already failing tests can still receive a new case.
pub fn append_tests(source: &str, existing: &str, new: &str) -> Check<String> {
    let m = parse::program(source)?;
    parse::suite(&m, new).map_err(|why| format!("new test {why}"))?;
    let separator = if existing.is_empty() {
        ""
    } else if existing.ends_with('\n') {
        "\n"
    } else {
        "\n\n"
    };
    let joined = format!("{existing}{separator}{new}");
    parse::suite(&m, &joined).map_err(|why| format!("test {why}"))?;
    Ok(joined)
}

/// Run a developer test file. Each group starts with fresh state. A
/// refusal must reach the callee and fail its precondition specifically.
pub fn test_program(source: &str, suite: &str) -> Check<String> {
    use std::fmt::Write;
    check_definitions(source)?;
    let module = parse::program(source)?;
    let tests = parse::suite(&module, suite).map_err(|why| format!("test {why}"))?;
    let plural = |n: usize| if n == 1 { "" } else { "s" };
    let mut out = String::new();
    let mut count = 0;
    let mut interpreter = interpret::Session::new(source, None)?;
    for (name, steps) in &tests {
        interpreter.reset();
        let mut machines = Machines::new();
        for step in steps {
            let reply = invoke(
                &module,
                &mut machines,
                &mut interpreter,
                step.name.clone(),
                step.args.clone(),
            );
            reply.and_then(|r| r.check(&step.expected)).map_err(|why| {
                format!("test {name} · line {} · {} — {why}", step.line, step.name)
            })?;
            count += 1;
        }
        writeln!(
            out,
            "ok · {name} · {} check{}",
            steps.len(),
            plural(steps.len())
        )
        .unwrap();
    }
    write!(
        out,
        "{} test{} passed · {count} check{} · functional calls only",
        tests.len(),
        plural(tests.len()),
        plural(count)
    )
    .unwrap();
    Ok(out)
}

/// Ask whether this particular result satisfies all the obligations,
/// leaving all proposed state updates as computed. The active call may
/// refer to a library function with no deployment.
pub fn compare_return(source: &str, call: &str, result: &str) -> Check<String> {
    let m = parse::program(source)?;
    let (name, args) =
        parse::invocation(&m, call).map_err(|why| format!("proposed call — {why}"))?;
    let f = m
        .functions
        .iter()
        .find(|f| f.name == name)
        .ok_or_else(|| format!("no function named '{name}'"))?;
    let inputs = arguments(f, &args)?;
    let data = parse::answer(&m, result).map_err(|why| format!("proposed return value — {why}"))?;
    f.output
        .accepts(&data)
        .map_err(|why| format!("proposed return value — {why}"))?;
    let values = data
        .atoms()
        .into_iter()
        .map(Atom::number)
        .collect::<Check<Vec<_>>>()?;
    let p = definitions(source)?
        .into_iter()
        .find(|p| p.name == name)
        .ok_or("missing function")?;
    let (actual, failed) = crate::contract::probe(&p, &inputs, &values)?;
    let render_value = |a: &[i32]| show(&f.output, &mut a.iter().copied());
    let verdict = if same(
        &f.output,
        &mut actual.iter().copied(),
        &mut values.iter().copied(),
    ) {
        "Matches the implementation".to_owned()
    } else if let Some(line) = failed {
        format!("Excluded at line {line}")
    } else {
        "Alternative permitted".to_owned()
    };
    Ok(format!("{verdict}\nProgram   {}\nCandidate {}\nOne call from initial state. The proposed state updates are held fixed.",
        render_value(&actual),render_value(&values)))
}
