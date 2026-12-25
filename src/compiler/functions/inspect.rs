//! A read-only view of the actual checked function definitions. Clients
//! never need to infer signatures or entry points from a source regex.
use super::*;
use crate::project::SourceMap;
use std::fmt::Write;

// This is a type-correct template. A domain-specific precondition may
// still refuse it. A feasibility witness is a separate proof obligation.
fn seed(t: &Type) -> String {
    match t {
        Type::Scalar(ty) if ty.bit => "false".into(),
        Type::Scalar(ty) => 0.clamp(ty.lo, ty.hi).to_string(),
        Type::Enum(e) => {
            let suffix = e
                .argument(0)
                .map(|x| format!("({})", seed(x)))
                .unwrap_or_default();
            format!("{}.{}{suffix}", e.name, e.cases[0])
        }
        Type::Optional(t) => format!("none({})", t.spelling()),
        Type::Array(n, t) => format!("[{}; {n}]", seed(t)),
        Type::Record(name, fields) => format!(
            "{name} {{ {} }}",
            fields
                .iter()
                .map(|(key, t)| format!("{key}: {}", seed(t)))
                .collect::<Vec<_>>()
                .join(", ")
        ),
    }
}

fn bytes(ports: &[(String, Port)]) -> usize {
    ports.iter().map(|(_, p)| if p.bit { 1 } else { 4 }).sum()
}

fn activation(p: &Program) -> String {
    if p.deadline == 0 {
        return String::new();
    }
    let how = match p.release {
        Release::Call => "isolated call".to_string(),
        Release::Every => format!("every {}us", p.period),
        Release::Sporadic => format!("sporadic {}us", p.period),
    };
    format!(
        "{how} · deadline {}us · freshness {}us",
        p.deadline, p.fresh
    )
}

pub fn inspect(source: &str, rows: bool) -> Check<String> {
    inspect_source(source, rows, SourceMap::default())
}

pub(crate) fn inspect_source(source: &str, rows: bool, files: SourceMap) -> Check<String> {
    let m = parse::program(source)?;
    let checked = expanded(&m)?;
    let mut result = String::new();
    for (f, p) in m.functions.iter().zip(&checked) {
        let name = &p.name;
        if !m.scope.public(name) {
            continue;
        }
        let line = f.line;
        let args = f
            .params
            .iter()
            .map(|(k, t)| format!("{k}: {}", t.spelling()))
            .collect::<Vec<_>>()
            .join(", ");
        let mut signature = format!("{name}({args}) -> {}", f.output.spelling());
        if f.shared {
            signature.insert_str(0, "shared ");
        }
        if let Some(cap) = f.budget {
            write!(signature, " budget {cap} ops").unwrap();
        }
        if let Some(depth) = f.history {
            write!(signature, " history {depth}").unwrap();
        }
        let input = bytes(&p.inputs);
        let output = bytes(&p.outputs);
        let pre = f.requires.len();
        let post = f.ensures.len();
        let ops = p.code.len();
        let cells = p.states.len();
        let binding = activation(p);
        let values = f
            .params
            .iter()
            .map(|(_, t)| seed(t))
            .collect::<Vec<_>>()
            .join(", ");
        let call = format!("{name}({values})");
        let (callee, args) = parse::invocation(&m, &call)?;
        if callee != *name {
            return Err("call template resolves to another function".into());
        }
        execute::arguments(f, &args)?;
        if rows {
            writeln!(result,"{line}\t{name}\t{signature}\t{ops}\t{cells}\t{input}\t{output}\t{pre}\t{post}\t{binding}\t{call}").unwrap();
        } else {
            let at = files
                .get(line)
                .map_or_else(|| format!("line {line}"), |(path, n)| format!("{path}:{n}"));
            writeln!(result, "{signature}  ·  {at}").unwrap();
            if name.contains('.') {
                let base = name.split('[').next().unwrap();
                for (alias, target) in &m.scope.bindings {
                    if base == target {
                        writeln!(result, "  Imported as {alias}{}", &name[base.len()..]).unwrap();
                    }
                }
            }
            if let Some(detail) = p.sharing_report() {
                writeln!(result, "  {detail}").unwrap();
            }
            if !p.invariants.is_empty() {
                writeln!(
                    result,
                    "  State invariants {} · includes nested instances",
                    p.invariants.len()
                )
                .unwrap();
            }
            if !binding.is_empty() {
                writeln!(result, "  Entry · {binding}").unwrap();
            }
            writeln!(
                result,
                "  {ops} operations · {cells} persistent cells · {input} B in · {output} B out"
            )
            .unwrap();
            writeln!(
                result,
                "  requires {pre} · ensures {post} · template {call}\n"
            )
            .unwrap();
        }
        if result.len() > 1024 * 1024 {
            return Err("function listing exceeds 1 MiB".into());
        }
    }
    if rows {
        result.pop();
    } else {
        result.push_str("Typed templates may still fail preconditions. Counts describe each standalone call. No proof or host admission.");
    }
    Ok(result)
}
