//! Runtime source values have no registers and no representations of
//! hidden payloads. Register results are decoded only at the comparison.
use super::*;
use std::fmt::{self, Display};

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum Value {
    Bool(bool),
    Int(i32),
    Label(String),
    Variant(String, Box<Value>),
    Record(String, Vec<(String, Value)>),
    Array(Vec<Value>),
    Some(Box<Value>),
    None,
}

impl Display for Value {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Bool(b) => write!(out, "{b}"),
            Self::Int(x) => write!(out, "{x}"),
            Self::Label(label) => out.write_str(label),
            Self::Variant(label, value) => write!(out, "{label}({value})"),
            Self::None => out.write_str("none"),
            Self::Some(x) => write!(out, "some({x})"),
            Self::Array(xs) => {
                out.write_str("[")?;
                for (i, x) in xs.iter().enumerate() {
                    if i != 0 {
                        out.write_str(", ")?;
                    }
                    write!(out, "{x}")?;
                }
                out.write_str("]")
            }
            Self::Record(name, fields) => {
                write!(out, "{name} {{ ")?;
                for (i, (k, x)) in fields.iter().enumerate() {
                    if i != 0 {
                        out.write_str(", ")?;
                    }
                    write!(out, "{k}: {x}")?;
                }
                out.write_str(" }")
            }
        }
    }
}

impl Value {
    fn label(ty: &Enumeration, n: i32) -> Eval<Self> {
        let v = ty.cases.get(n as usize).ok_or("invalid enum value")?;
        Ok(Self::Label(format!("{}.{v}", ty.name)))
    }

    pub(super) fn inject(label: Self, x: Self) -> Eval<Self> {
        let Self::Label(name) = label else {
            return Err("invalid constructor".into());
        };
        Ok(Self::Variant(name, Box::new(x)))
    }
    pub(super) fn bind_pattern(
        &self,
        m: &Module,
        pattern: &Pattern,
        env: &mut Locals,
    ) -> Eval<bool> {
        let Self::Label(want) = Self::atom(m, pattern.label)? else {
            return Err("expected enum pattern".into());
        };
        match self {
            Self::Label(actual) => Ok(*actual == want && pattern.binder.is_none()),
            Self::Variant(actual, value) if *actual == want => {
                let key = pattern.binder.as_ref().ok_or("missing pattern binding")?;
                env.push(key, (**value).clone());
                Ok(true)
            }
            _ => Ok(false),
        }
    }

    pub(super) fn atom(m: &Module, a: Atom) -> Eval<Self> {
        let raw = a.number()?;
        if let Some(tag) = a.tag {
            let ty = m
                .types
                .values()
                .find_map(|t| match t {
                    Type::Enum(e) if e.id == tag => Some(e),
                    _ => None,
                })
                .ok_or("unknown enum declaration")?;
            Self::label(ty, raw)
        } else if a.ty.bit {
            Ok(Self::Bool(raw == 1))
        } else {
            Ok(Self::Int(raw))
        }
    }
    pub(super) fn literal(m: &Module, v: &Data) -> Eval<Self> {
        Ok(match v {
            Data::One(a) => Self::atom(m, *a)?,
            Data::Variant(a, fields) => {
                let label = Self::atom(m, *a)?;
                let n = a.number()? as usize;
                if let Some((_, x)) = fields.iter().find(|(i, _)| *i == n) {
                    Self::inject(label, Self::literal(m, x)?)?
                } else {
                    label
                }
            }
            Data::Optional(a, x) => {
                if a.number()? == 1 {
                    Self::Some(Box::new(Self::literal(m, x)?))
                } else {
                    Self::None
                }
            }
            Data::Array(xs) => Self::Array(
                xs.iter()
                    .map(|x| Self::literal(m, x))
                    .collect::<Eval<_>>()?,
            ),
            Data::Record(n, fields) => Self::Record(
                n.clone(),
                fields
                    .iter()
                    .map(|(k, x)| Ok((k.clone(), Self::literal(m, x)?)))
                    .collect::<Eval<_>>()?,
            ),
        })
    }

    /// Read exactly one value, retaining no bytes or fields from absent payloads.
    pub(super) fn read(t: &Type, words: &mut impl Iterator<Item = i32>) -> Eval<Self> {
        Ok(match t {
            Type::Scalar(ty) => {
                let v = words.next().ok_or("missing scalar")?;
                if v < ty.lo || v > ty.hi {
                    return Err("scalar outside declared range".into());
                }
                if ty.bit {
                    Self::Bool(v == 1)
                } else {
                    Self::Int(v)
                }
            }
            Type::Enum(e) => {
                let code = words.next().ok_or("missing enum tag")?;
                let mut out = Self::label(e, code)?;
                for (n, t) in &e.payloads {
                    let x = Self::read(t, words)?;
                    if code == *n as i32 {
                        out = Self::inject(out, x)?;
                    }
                }
                out
            }
            Type::Optional(ty) => {
                let flag = words.next();
                let payload = Self::read(ty, words)?;
                match flag {
                    Some(0) => Self::None,
                    Some(1) => Self::Some(Box::new(payload)),
                    _ => return Err("invalid optional discriminator".into()),
                }
            }
            Type::Array(n, ty) => Self::Array(
                (0..*n)
                    .map(|_| Self::read(ty, words))
                    .collect::<Eval<_>>()?,
            ),
            Type::Record(n, fields) => Self::Record(
                n.clone(),
                fields
                    .iter()
                    .map(|(k, ty)| Ok((k.clone(), Self::read(ty, words)?)))
                    .collect::<Eval<_>>()?,
            ),
        })
    }

    pub(super) fn truth(&self) -> Eval<bool> {
        match self {
            Self::Bool(x) => Ok(*x),
            _ => Err("expected a truth value".into()),
        }
    }
    pub(super) fn int(&self) -> Eval<i32> {
        match self {
            Self::Int(x) => Ok(*x),
            _ => Err("expected an integer".into()),
        }
    }
    pub(super) fn sequence(self) -> Eval<Vec<Value>> {
        match self {
            Self::Array(xs) => Ok(xs),
            _ => Err("expected an array".into()),
        }
    }
    pub(super) fn select(&mut self, key: &Index) -> Eval<&mut Value> {
        match (self, key) {
            (Self::Array(xs), Index::At(i)) => xs.get_mut(*i).ok_or("index outside array".into()),
            (Self::Record(_, fs), Index::Key(k)) => fs
                .iter_mut()
                .find(|(n, _)| n == k)
                .map(|(_, x)| x)
                .ok_or("field missing".into()),
            _ => Err("invalid selection".into()),
        }
    }

    // Use wide arithmetic for the source interpretation. In particular,
    // the remainder of MIN by -1 is zero, although the quotient overflows.
    pub(super) fn narrow(v: i64) -> Eval<Self> {
        Ok(Self::Int(v.try_into().map_err(|_| "integer overflow")?))
    }
    pub(super) fn calc(&self, op: Update, other: &Self) -> Eval<Self> {
        use Update::{Binary as B, Remainder};
        match op {
            B(Bin::And) => return Ok(Self::Bool(self.truth()? && other.truth()?)),
            B(Bin::Or) => return Ok(Self::Bool(self.truth()? || other.truth()?)),
            B(Bin::Eq) => return Ok(Self::Bool(self == other)),
            B(Bin::Ne) => return Ok(Self::Bool(self != other)),
            _ => (),
        }
        let x = i64::from(self.int()?);
        let y = i64::from(other.int()?);
        match op {
            B(Bin::Add) => Self::narrow(x + y),
            B(Bin::Sub) => Self::narrow(x - y),
            B(Bin::Mul) => Self::narrow(x * y),
            B(Bin::Div) if y != 0 => Self::narrow(x / y),
            Remainder if y != 0 => Self::narrow(x % y),
            B(Bin::Min) => Self::narrow(x.min(y)),
            B(Bin::Max) => Self::narrow(x.max(y)),
            B(Bin::Lt) => Ok(Self::Bool(x < y)),
            B(Bin::Le) => Ok(Self::Bool(x <= y)),
            B(Bin::Gt) => Ok(Self::Bool(x > y)),
            B(Bin::Ge) => Ok(Self::Bool(x >= y)),
            _ => Err("invalid arithmetic operation".into()),
        }
    }
}
