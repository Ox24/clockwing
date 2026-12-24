//! Eliminate transfers inside bounded loops before register allocation.
//! One private control value is enough even for nested loops. Continuing
//! is consumed by the iteration, breaking by the loop, and returning by
//! the function. No backwards jump or runtime stack is introduced.
use super::*;
use std::collections::VecDeque;

// Source names cannot contain '$'. All helpers below use ordinary typed
// statements, so predicates, selections, and the final check are charged.
const CONTROL: &str = "$flow";
const VALUE: &str = "$value";
const RUN: i32 = 0;
const ADVANCE: i32 = 1;
const STOP: i32 = 2;
const EXIT: i32 = 3;

#[derive(Default, Copy, Clone)]
struct Effects {
    returns: bool,
    stops: bool,
    advances: usize,
    closed: bool,
}

impl Effects {
    fn transfers(self) -> bool {
        self.returns || self.stops || self.advances != 0
    }
    fn merge(self, b: Self, closed: bool) -> Self {
        Self {
            returns: self.returns || b.returns,
            stops: self.stops || b.stops,
            advances: self.advances + b.advances,
            closed,
        }
    }
    fn outside(self) -> Self {
        Self {
            returns: self.returns,
            ..Self::default()
        }
    }
}

fn needed(code: &[Line], inside: bool) -> bool {
    code.iter().any(|s| match &s.action {
        Action::Jump(_) => true,
        Action::Return(_) => inside,
        Action::If(_, a, b) => needed(a, inside) || needed(b, inside),
        // A match has a single continuation outside all pattern scopes.
        // Normalize early returns even when it is outside a loop.
        Action::Match(_, arms) => arms.iter().any(|(_, body)| needed(body, true)),
        Action::Unpack(_, _, a, b) => needed(a, true) || needed(b, true),
        Action::For(_, _, _, b) | Action::While(_, _, b) => needed(b, true),
        _ => false,
    })
}

fn literal(line: usize, d: Data) -> Expr {
    Expr {
        line,
        focus: Location::default(),
        depth: 1,
        node: Node::Const(d),
    }
}
fn number(line: usize, v: i32) -> Expr {
    literal(line, Data::int(v))
}
fn read(line: usize, key: &str) -> Expr {
    Expr {
        line,
        focus: Location::default(),
        depth: 1,
        node: Node::Name(key.into()),
    }
}
fn is(line: usize, v: i32) -> Expr {
    Expr {
        line,
        focus: Location::default(),
        depth: 2,
        node: Node::Binary(
            Bin::Eq,
            Box::new(read(line, CONTROL)),
            Box::new(number(line, v)),
        ),
    }
}
fn set(line: usize, key: &str, x: Expr) -> Line {
    Line {
        line,
        action: Action::Set(key.into(), vec![], None, x),
    }
}
fn signal(line: usize, v: i32) -> Line {
    set(line, CONTROL, number(line, v))
}
fn when(line: usize, v: i32, body: Vec<Line>) -> Line {
    Line {
        line,
        action: Action::If(is(line, v), body, vec![]),
    }
}
fn consume(line: usize, v: i32) -> Line {
    when(line, v, vec![signal(line, RUN)])
}

// After suffix placement, a final advance at the end of an iteration
// already has exactly the effect of ordinary fallthrough. Strip it only
// along terminal branches. Never descend into an inner loop.
fn fallthrough(body: &mut Vec<Line>, depth: u8) -> usize {
    if depth == 0 {
        return 0;
    }
    match body.last_mut().map(|stmt| &mut stmt.action) {
        Some(Action::If(_, a, b) | Action::Unpack(_, _, a, b)) => {
            fallthrough(a, depth - 1) + fallthrough(b, depth - 1)
        }
        Some(Action::Match(_, arms)) => arms
            .iter_mut()
            .map(|(_, body)| fallthrough(body, depth - 1))
            .sum(),
        Some(Action::Set(name, path, None, expr))
            if name == CONTROL
                && path.is_empty()
                && matches!(&expr.node, Node::Const(x) if *x == Data::int(ADVANCE)) =>
        {
            body.pop();
            1
        }
        _ => 0,
    }
}

fn sequence(code: Vec<Line>, inside: bool) -> Check<(Vec<Line>, Effects)> {
    let mut suffix = VecDeque::new();
    let mut effects = Effects::default();
    let mut nested = 0;
    for Line { line, action } in code.into_iter().rev() {
        let mut current = Effects::default();
        let mut prefix = vec![];
        match action {
            Action::Jump(stop) => {
                if !inside {
                    return Err(format!("line {line} — break and continue require a loop"));
                }
                current = Effects {
                    stops: stop,
                    advances: usize::from(!stop),
                    closed: true,
                    returns: false,
                };
                prefix.push(signal(line, if stop { STOP } else { ADVANCE }));
            }
            Action::Return(value) => {
                current.returns = true;
                current.closed = true;
                prefix.push(set(line, VALUE, value));
                prefix.push(signal(line, EXIT));
            }
            Action::If(test, yes, no) => {
                let (mut yes, a) = sequence(yes, inside)?;
                let (mut no, b) = sequence(no, inside)?;
                current = a.merge(b, a.closed && b.closed);
                // A sole fallthrough inherits the original predicate.
                // E.g. after 'if x==255 {continue;}', x is at most 254.
                if !suffix.is_empty()
                    && ((a.closed && no.is_empty()) || (b.closed && yes.is_empty()))
                {
                    nested += 1;
                    if nested > 32 {
                        return Err(format!("line {line} — more than 32 guarded continuations"));
                    }
                    let rest = std::mem::take(&mut suffix).into();
                    if a.closed {
                        no = rest;
                    } else {
                        yes = rest;
                    }
                }
                prefix.push(Line {
                    line,
                    action: Action::If(test, yes, no),
                });
            }
            Action::Match(key, arms) => {
                let mut branches = Vec::with_capacity(arms.len());
                current.closed = true;
                for (tag, body) in arms {
                    let (body, e) = sequence(body, inside)?;
                    current = current.merge(e, current.closed && e.closed);
                    branches.push((tag, body));
                }
                prefix.push(Line {
                    line,
                    action: Action::Match(key, branches),
                });
            }
            Action::Unpack(key, name, yes, no) => {
                let (yes, a) = sequence(yes, inside)?;
                let (no, b) = sequence(no, inside)?;
                current = a.merge(b, a.closed && b.closed);
                prefix.push(Line {
                    line,
                    action: Action::Unpack(key, name, yes, no),
                });
            }
            Action::For(k, from, to, body) => {
                let (mut body, e) = sequence(body, true)?;
                let advance = e.advances != 0 && fallthrough(&mut body, 64) != e.advances;
                if e.stops || e.returns {
                    body = vec![when(line, RUN, body)];
                }
                if advance {
                    body.push(consume(line, ADVANCE));
                }
                prefix.push(Line {
                    line,
                    action: Action::For(k, from, to, body),
                });
                if e.stops {
                    prefix.push(consume(line, STOP));
                }
                current = e.outside();
            }
            Action::While(test, n, body) => {
                let (mut body, e) = sequence(body, true)?;
                let test = if e.stops || e.returns {
                    Expr::new(
                        line,
                        Node::Binary(Bin::And, Box::new(is(line, RUN)), Box::new(test)),
                    )?
                } else {
                    test
                };
                if e.advances != 0 && fallthrough(&mut body, 64) != e.advances {
                    body.push(consume(line, ADVANCE));
                }
                prefix.push(Line {
                    line,
                    action: Action::While(test, n, body),
                });
                if e.stops {
                    prefix.push(consume(line, STOP));
                }
                current = e.outside();
            }
            _ => prefix.push(Line { line, action }),
        }
        if current.closed && !suffix.is_empty() {
            return Err(format!(
                "line {line} — unreachable statements after a transfer"
            ));
        }
        if current.transfers() && !suffix.is_empty() {
            nested += 1;
            if nested > 32 {
                return Err(format!("line {line} — more than 32 guarded continuations"));
            }
            let rest = when(line, RUN, suffix.into());
            suffix = VecDeque::from([rest]);
        }
        for item in prefix.into_iter().rev() {
            suffix.push_front(item);
        }
        effects = current.merge(effects, current.closed || effects.closed);
    }
    Ok((suffix.into(), effects))
}

pub(super) fn lower(code: Vec<Line>, output: &Type, line: usize) -> Check<Vec<Line>> {
    if !needed(&code, false) {
        return Ok(code);
    }
    let end = code.last().map_or(line, |s| s.line);
    let (body, e) = sequence(code, false)?;
    // Treat every loop as possibly falling through. A conditional return
    // inside it never supplies an implicit default for the function.
    if !e.closed || !e.returns {
        return Err(format!(
            "line {line} — function needs a return on every path including loop fallthrough"
        ));
    }
    let mut result = vec![
        Line {
            line,
            action: Action::Bind(CONTROL.into(), true, None, number(line, RUN)),
        },
        Line {
            line,
            action: Action::Bind(
                VALUE.into(),
                true,
                Some(output.clone()),
                literal(line, output.zero()),
            ),
        },
    ];
    result.extend(body);
    result.push(Line {
        line: end,
        action: Action::Check(is(end, EXIT)),
    });
    result.push(Line {
        line: end,
        action: Action::Return(read(end, VALUE)),
    });
    Ok(result)
}
