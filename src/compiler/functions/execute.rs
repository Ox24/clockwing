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

pub fn evaluate(src: &str, expressions: &[String]) -> Check<String> {
    if expressions.is_empty() || expressions.len() > 4096 {
        return Err("expected 1 to 4,096 calls, for example 'sum([2, 4, 6])'".into());
    }
    let module = parse::program(src)?;
    let mut replies = vec![];
    let mut machines = BTreeMap::new();
    for expr in expressions {
        let (name, args) = parse::invocation(&module, expr)?;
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
            let p = lower::expand(&module, entry)?;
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
        if frame.fault != Fault::Ok {
            return Err(format!(
                "call {} to {name} failed: {:?}",
                replies.len() + 1,
                frame.fault
            ));
        }
        let mut values = p.outputs.iter().map(|(_, q)| q.read(frame.output));
        replies.push(show(&function.output, &mut values));
    }
    Ok(replies.join("\n"))
}
