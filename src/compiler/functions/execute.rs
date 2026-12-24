//! Evaluate a function without an activation policy, clock, profile or
//! hardware. Calls with the same name retain that instance's private state.
use super::*;

fn show(t: &Type, values: &mut impl Iterator<Item = i32>) -> String {
    match t {
        Type::Enum(e) => {
            let code = values.next().expect("checked enum result") as usize;
            format!("{}.{}", e.name, e.cases[code])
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
            let x = show(t, values);
            if present {
                format!("some({x})")
            } else {
                "none".into()
            }
        }
        Type::Array(n, x) => format!(
            "[{}]",
            (0..*n)
                .map(|_| show(x, values))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        Type::Record(name, fields) => format!(
            "{name} {{ {} }}",
            fields
                .iter()
                .map(|(k, t)| format!("{k}: {}", show(t, values)))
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
    fn check(&self, want: Option<&Data>) -> Check<()> {
        let Some(value) = want else {
            if self.fault == Fault::Precondition {
                return Ok(());
            }
            return Err(format!(
                "expected a refused precondition, got {}",
                self.display()
            ));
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
        Type::Enum(_) | Type::Scalar(_) => a.next() == b.next(),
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
    name: String,
    args: Vec<Data>,
) -> Check<Reply<'a>> {
    let function = module
        .functions
        .iter()
        .find(|f| f.name == name)
        .ok_or_else(|| format!("no function named '{name}'"))?;
    if function.params.len() != args.len() {
        return Err(format!(
            "'{name}' expects {} arguments",
            function.params.len()
        ));
    }
    for ((n, t), v) in function.params.iter().zip(&args) {
        t.accepts(v)
            .map_err(|why| format!("argument {n} — {why}"))?
    }
    if !machines.contains_key(&name) {
        // A functional test uses zero elapsed time. The internal sentinel
        // values here are never used for admission, scheduling or proof.
        let plain = Entry {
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
    let data = args
        .iter()
        .flat_map(Data::atoms)
        .map(Atom::number)
        .collect::<Check<Vec<_>>>()?;
    let image = p.image(&data)?;
    let task = p.task(0);
    let frame = m.prepare(&task, &image, Stamp::default()).finish(0);
    let values = p
        .outputs
        .iter()
        .map(|(_, q)| q.read(frame.output))
        .collect();
    Ok(Reply {
        output: &function.output,
        values,
        fault: frame.fault,
    })
}

pub fn evaluate(src: &str, expressions: &[String]) -> Check<String> {
    if expressions.is_empty() || expressions.len() > 4096 {
        return Err("expected 1 to 4,096 calls, for example 'sum([2, 4, 6])'".into());
    }
    let module = parse::program(src)?;
    let mut replies = vec![];
    let mut machines = Machines::new();
    for expr in expressions {
        let (name, args) = parse::invocation(&module, expr)?;
        let reply = invoke(&module, &mut machines, name.clone(), args)?;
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

/// Run a developer test file. Each group starts with fresh state. A
/// refusal must reach the callee and fail its precondition specifically.
pub fn test_program(source: &str, suite: &str) -> Check<String> {
    use std::fmt::Write;
    check_definitions(source)?;
    let module = parse::program(source)?;
    let tests = parse::suite(&module, suite)?;
    let plural = |n: usize| if n == 1 { "" } else { "s" };
    let mut out = String::new();
    let mut count = 0;
    for (name, steps) in &tests {
        let mut machines = Machines::new();
        for step in steps {
            let reply = invoke(&module, &mut machines, step.name.clone(), step.args.clone());
            reply
                .and_then(|r| r.check(step.expected.as_ref()))
                .map_err(|why| {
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
