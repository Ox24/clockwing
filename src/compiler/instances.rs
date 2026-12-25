//! Statically instantiate separately checked blocks. A template is a local
//! register graph with numbered formal inputs and named result registers.
//! Neither calls nor pointers to state reach the scan kernel.
use super::{empty, tokenize, Parser, Program, Ty, Value};
use crate::{
    core::{Op, Port},
    Check,
};
use std::collections::BTreeMap;
use std::fmt::Write;
use std::ops::Range;

const DEFINITIONS: usize = 32;
const INSTANCES: usize = 64;
const DEPTH: usize = 12;
const PINS: usize = 32;

/// Source and storage ownership of a static call, in preorder. Half-open
/// ranges include children and exclude argument evaluation in the caller.
#[derive(Clone, Debug)]
pub struct Instance {
    pub path: String,
    pub block: String,
    pub line: usize,
    pub slots: Range<usize>,
    pub cells: Range<usize>,
    pub inputs: Vec<(String, u8)>,
    pub outputs: Vec<(String, u8)>,
}

#[derive(Clone, Copy)]
pub(super) enum Destination {
    Physical(Port),
    State(u8),
    Export,
}

#[derive(Default)]
pub(super) struct Interface {
    inputs: Vec<(String, Ty)>,
    outputs: Vec<(String, Ty)>,
}

pub(super) struct Template {
    local: Program,
    inputs: Vec<(String, Ty)>,
    exports: Vec<(String, Value)>,
}

pub(super) type Definitions = BTreeMap<String, Template>;

impl Program {
    pub fn owner(&self, slot: usize) -> Option<&Instance> {
        self.instances
            .iter()
            .rfind(|call| call.slots.contains(&slot))
    }

    /// Every requested register has a retained definition, including
    /// programs that do not opt into sharing.
    pub fn slot_map(&self) -> Vec<usize> {
        if self.occurrences.is_empty() {
            return (0..self.code.len()).collect();
        }
        self.occurrences
            .iter()
            .map(|op| usize::from(op.slot))
            .collect()
    }

    /// The kernel proof checks the first two columns against the independent
    /// source expansion. Source positions and call names aid navigation.
    pub fn slots(&self) -> String {
        let mut s = String::from("request\tslot\tfirst\tsource\tcall\tfunction\tinstruction\n");
        let mut first = vec![None; self.code.len()];
        for (request, slot) in self.slot_map().into_iter().enumerate() {
            let at = *first[slot].get_or_insert(request);
            let op = self.occurrences.get(request);
            let line = op.map_or(self.lines[slot], |o| o.line);
            let (name, site) = op
                .and_then(|o| self.functions.get(o.call))
                .map_or((self.name.as_str(), line), |call| {
                    (call.name.as_str(), call.line)
                });
            let instruction = self.code[slot];
            writeln!(
                s,
                "{request}\t{slot}\t{at}\t{line}\t{site}\t{name}\t{instruction:?}"
            )
            .unwrap();
        }
        s
    }

    pub(crate) fn sharing_report(&self) -> Option<String> {
        (self.reused > 0).then(|| {
            format!(
                "shared values · {} requested · {} reused · {} retained operations",
                self.code.len() + self.reused,
                self.reused,
                self.code.len()
            )
        })
    }

    /// The intermediate representation with source and storage locations.
    pub fn listing(&self) -> String {
        let mut s = String::new();
        if !self.functions.is_empty() {
            writeln!(
                s,
                "{} · {:?} · deadline {} us",
                self.name, self.release, self.deadline
            )
            .unwrap();
            writeln!(s, "Reused literal loads · {}", self.shared_literals).unwrap();
            if let Some(detail) = self.sharing_report() {
                writeln!(s, "{detail}").unwrap();
            }
            for c in &self.functions {
                let cap = c.budget.map_or(String::new(), |n| format!(" / {n}"));
                writeln!(
                    s,
                    "fn {}  line {}  slots {}..{}  {}{} ops",
                    c.name,
                    c.line,
                    c.start,
                    c.end,
                    c.end - c.start,
                    cap
                )
                .unwrap();
            }
            for (name, q) in &self.inputs {
                writeln!(s, "argument {name}  offset {}", q.at).unwrap()
            }
            for (name, q) in &self.outputs {
                writeln!(s, "return {name}  offset {}", q.at).unwrap()
            }
        }
        for call in &self.instances {
            if !self.functions.is_empty() {
                writeln!(
                    s,
                    "step {} = {}  line {}  slots {:?}  cells {:?}",
                    call.path, call.block, call.line, call.slots, call.cells
                )
                .unwrap();
                continue;
            }
            let ports = |pairs: &[(String, u8)]| {
                pairs
                    .iter()
                    .map(|(key, value)| format!("{key}=%{value}"))
                    .collect::<Vec<_>>()
                    .join(", ")
            };
            writeln!(
                s,
                "{} = {}({}) -> {}  line {}  slots {:?}  cells {:?}",
                call.path,
                call.block,
                ports(&call.inputs),
                ports(&call.outputs),
                call.line,
                call.slots,
                call.cells
            )
            .unwrap();
        }
        if !self.instances.is_empty() || !self.functions.is_empty() {
            for (i, name) in self.states.iter().enumerate() {
                writeln!(s, "cell {i}  {name} = {}", self.initial[i]).unwrap();
            }
            s.push('\n');
        }
        for (i, (op, l)) in self.code.iter().zip(&self.lines).enumerate() {
            write!(s, "{i:3}  line {l:3}  {op:?}").unwrap();
            if let Some(owner) = self.owner(i) {
                write!(s, "  [{}]", owner.path).unwrap();
            }
            s.push('\n');
        }
        s
    }
}

impl Parser<'_> {
    pub(super) fn formal(&mut self, kind: &str, name: String) -> Check<()> {
        let ty = self.ty()?;
        let interface = self.interface.as_mut().unwrap();
        if kind == "output" {
            if interface.outputs.len() >= PINS {
                return Err(format!("more than {PINS} block outputs"));
            }
            interface.outputs.push((name.clone(), ty));
            self.writers.insert(name, (Destination::Export, ty));
        } else {
            if interface.inputs.len() >= PINS {
                return Err(format!("more than {PINS} block inputs"));
            }
            // In a local graph the address is an argument ordinal. It is
            // never read as a byte offset or exported as part of the task.
            let param = Port {
                at: interface.inputs.len() as u8,
                bit: ty.bit,
                low: ty.lo,
                high: ty.hi,
            };
            interface.inputs.push((name.clone(), ty));
            let x = self.emit(Op::Input(param), ty)?;
            self.names.insert(name, x);
        }
        Ok(())
    }

    fn arguments(&mut self, block: &Template) -> Check<Vec<(String, u8)>> {
        self.want("(")?;
        let mut bound = vec![None; block.inputs.len()];
        if self.peek() != ")" {
            loop {
                let key = self.ident()?;
                let i = block
                    .inputs
                    .iter()
                    .position(|(name, _)| name == &key)
                    .ok_or_else(|| format!("unknown input '{}.{key}'", block.local.name))?;
                if bound[i].is_some() {
                    return Err(format!("duplicate argument '{key}'"));
                }
                self.want("=")?;
                let expression = self.expr(0, 0)?;
                expression
                    .1
                    .fits(block.inputs[i].1)
                    .map_err(|e| format!("argument '{}.{key}' — {e}", block.local.name))?;
                bound[i] = Some(expression.0);
                if self.peek() != "," {
                    break;
                }
                self.take()?;
            }
        }
        self.want(")")?;
        block
            .inputs
            .iter()
            .zip(bound)
            .map(|((name, _), slot)| {
                Ok((
                    name.clone(),
                    slot.ok_or_else(|| format!("missing argument '{name}'"))?,
                ))
            })
            .collect()
    }

    pub(super) fn instantiate(&mut self, name: String, defs: &Definitions) -> Check<()> {
        self.want("=")?;
        let kind = self.ident()?;
        let block = defs.get(&kind).ok_or_else(|| {
            format!("unknown block '{kind}' — declare it before use, recursion is forbidden")
        })?;
        let src = &block.local;
        if self.p.instances.len() + 1 + src.instances.len() > INSTANCES {
            return Err(format!("more than {INSTANCES} expanded instances"));
        }
        if src
            .instances
            .iter()
            .any(|c| c.path.split('.').count() >= DEPTH)
        {
            return Err(format!("instance depth exceeds {DEPTH}"));
        }
        let base = self.p.states.len();
        let end = base + src.states.len();
        if end > self.p.state_limit() {
            return Err(format!(
                "instance '{name}' would use {end} of {} state cells",
                self.p.state_limit()
            ));
        }
        self.body = true;
        let inputs = self.arguments(block)?;
        let start = self.p.code.len();
        let call_line = self.line;
        let qualify = |field: &str| format!("{name}.{field}");
        self.p.states.extend(src.states.iter().map(|s| qualify(s)));
        self.p.initial[base..end].copy_from_slice(&src.initial[..src.states.len()]);
        self.p.state_ranges.extend_from_slice(&src.state_ranges);

        // A placeholder aliases an existing register. The boundary vector
        // also maps empty ranges and the position just after the last slot.
        let mut slots: Vec<u8> = Vec::with_capacity(src.code.len());
        let mut boundaries = Vec::with_capacity(src.code.len() + 1);
        for (&op, &line) in src.code.iter().zip(&src.lines) {
            boundaries.push(self.p.code.len());
            let get = |a: u8| slots[a as usize];
            let next = match op {
                Op::Input(q) => {
                    slots.push(inputs[q.at as usize].1);
                    continue;
                }
                Op::Clock(_) => {
                    slots.push(0);
                    continue;
                }
                Op::Old(k) => Op::Old(base as u8 + k),
                Op::Const(v) => Op::Const(v),
                Op::Not(a) => Op::Not(get(a)),
                Op::Binary(b, l, r) => Op::Binary(b, get(l), get(r)),
                Op::Select(c, t, f) => Op::Select(get(c), get(t), get(f)),
                Op::Assert(a) => Op::Assert(get(a)),
                Op::Ensure(a) => Op::Ensure(get(a)),
                Op::Next(k, a) => Op::Next(base as u8 + k, get(a)),
                Op::Require(_) | Op::Write(..) => {
                    unreachable!("a block cannot own task I/O or assumptions")
                }
            };
            let index = u8::try_from(self.p.code.len()).map_err(|_| {
                format!("instance '{name}' exceeds 256 scan instructions on block line {line}")
            })?;
            self.p.code.push(next);
            self.p.lines.push(line);
            slots.push(index);
        }
        boundaries.push(self.p.code.len());
        let slot = |a: u8| slots[a as usize];
        for b in &src.blocks {
            let mut item = b.clone();
            item.name = qualify(&b.name);
            item.cell += base;
            item.first_slot = boundaries[b.first_slot];
            item.source = slot(b.source);
            item.output = slot(b.output);
            self.p.blocks.push(item);
        }
        let mut outputs = Vec::new();
        for (key, (r, ty)) in &block.exports {
            let value = slot(*r);
            self.names.insert(qualify(key), (value, *ty));
            outputs.push((key.clone(), value));
        }
        self.p.instances.push(Instance {
            path: name.clone(),
            block: kind,
            line: call_line,
            slots: start..self.p.code.len(),
            cells: base..end,
            inputs,
            outputs,
        });
        for child in &src.instances {
            let remap = |fields: &[(String, u8)]| {
                fields
                    .iter()
                    .map(|(key, r)| (key.clone(), slot(*r)))
                    .collect()
            };
            self.p.instances.push(Instance {
                path: qualify(&child.path),
                block: child.block.clone(),
                line: child.line,
                slots: boundaries[child.slots.start]..boundaries[child.slots.end],
                cells: (base + child.cells.start)..(base + child.cells.end),
                inputs: remap(&child.inputs),
                outputs: remap(&child.outputs),
            });
        }
        self.uses.insert(name);
        Ok(())
    }
}

type Row<'s> = (usize, Vec<&'s str>);

impl<'s> Parser<'s> {
    fn row(&mut self, (line, tokens): Row<'s>, defs: &Definitions) -> Check<()> {
        self.line = line;
        self.pos = 0;
        self.tokens = tokens;
        self.statement(defs)
            .map_err(|why| format!("line {line} — {why}"))
    }

    fn complete(&self) -> Check<()> {
        for name in self.writers.keys() {
            if !self.assigned.contains(name) {
                return Err(format!("missing writer for '{name}'"));
            }
        }
        Ok(())
    }
}

fn definition(rows: &[Row<'_>], task: &Program, defs: &Definitions) -> Check<Template> {
    let (line, header) = &rows[0];
    let mut local = empty();
    local.tokens = header.clone();
    local.pos = 1;
    local.p.name = local
        .ident()
        .map_err(|why| format!("line {line} — {why}"))?;
    if !local.peek().is_empty() {
        return Err(format!(
            "line {line} — expected only a block name after 'block'"
        ));
    }
    if defs.contains_key(&local.p.name) {
        return Err(format!("line {line} — duplicate block '{}'", local.p.name));
    }
    local.interface = Some(Interface::default());
    local.p.period = task.period;
    local.p.deadline = task.deadline;
    local.p.fresh = task.fresh;
    // Timers are specialized to this task. All instances sample one clock.
    if let Some(j) = task.clock() {
        local.p.code.push(Op::Clock(j));
        local.p.lines.push(*line);
    }
    for row in &rows[1..] {
        local.row(row.clone(), defs)?;
    }
    local
        .complete()
        .map_err(|why| format!("block '{}' — {why}", local.p.name))?;
    let interface = local.interface.unwrap();
    if interface.outputs.is_empty() {
        return Err(format!(
            "line {line} — block '{}' needs an output",
            local.p.name
        ));
    }
    let exports = interface
        .outputs
        .into_iter()
        .map(|(key, _)| {
            let reg = local.results[&key];
            (key, reg)
        })
        .collect();
    Ok(Template {
        local: local.p,
        inputs: interface.inputs,
        exports,
    })
}

pub fn compile(source: &str) -> Check<Program> {
    if source.len() > 65536 {
        return Err("task exceeds 64 KiB".into());
    }
    let mut rows = vec![];
    for (i, line) in source.lines().enumerate() {
        let line = line.split('#').next().unwrap().trim();
        if !line.is_empty() {
            rows.push((
                i + 1,
                tokenize(line).map_err(|why| format!("line {} — {why}", i + 1))?,
            ));
        }
    }
    let mut rest = rows.as_slice();
    let mut bodies = vec![];
    while let Some((line, tokens)) = rest.first() {
        if tokens[0] != "block" {
            break;
        }
        if bodies.len() >= DEFINITIONS {
            return Err(format!(
                "line {line} — more than {DEFINITIONS} block definitions"
            ));
        }
        let end = rest
            .iter()
            .position(|(_, t)| t.as_slice() == ["end"])
            .ok_or_else(|| format!("line {line} — block missing 'end'"))?;
        bodies.push(&rest[..end]);
        rest = &rest[end + 1..];
    }
    let mut defs = Definitions::new();
    let mut parser = empty();
    let mut task = rest.iter().cloned().peekable();
    parser.row(task.next().ok_or("missing task header")?, &defs)?;
    if task.peek().is_some_and(|(_, r)| r[0] == "clock") {
        parser.row(task.next().unwrap(), &defs)?;
    }
    for body in bodies {
        let block = definition(body, &parser.p, &defs)?;
        defs.insert(block.local.name.clone(), block);
    }
    for row in task {
        parser.row(row, &defs)?;
    }
    parser.complete()?;
    if parser.p.outputs.is_empty() {
        return Err("at least one output required".into());
    }
    Ok(parser.p)
}
