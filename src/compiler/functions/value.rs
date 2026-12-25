//! Values have a static shape. A leaf is a known literal or the result
//! of an earlier instruction. Record order is always declaration order.
use super::*;

/// Nominal identity is private to the module. The guest stores a bounded
/// tag followed by each data-bearing case in declaration order. No casts.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Enumeration {
    pub id: usize,
    pub name: String,
    pub cases: Vec<String>,
    pub payloads: Vec<(usize, Type)>,
}

impl Enumeration {
    pub fn argument(&self, n: usize) -> Option<&Type> {
        self.payloads
            .iter()
            .find(|(i, _)| *i == n)
            .map(|(_, ty)| ty)
    }

    /// Build a value without exposing the inactive fields to source code.
    /// Each such field must still satisfy its declared type on the wire.
    pub fn construct(&self, n: usize, payload: Option<Data>) -> Check<Data> {
        match (self.argument(n), payload.as_ref()) {
            (Some(t), Some(x)) => t
                .accepts(x)
                .map_err(|why| format!("{}.{} — {why}", self.name, self.cases[n]))?,
            (None, None) => (),
            _ => return Err(format!("wrong payload for {}.{}", self.name, self.cases[n])),
        }
        let mut value = self.default_case(n);
        if let (Data::Variant(_, fields), Some(x)) = (&mut value, payload) {
            let at = fields
                .iter_mut()
                .find(|(i, _)| *i == n)
                .ok_or("missing case storage")?;
            at.1 = x;
        }
        Ok(value)
    }

    fn default_case(&self, n: usize) -> Data {
        if self.payloads.is_empty() {
            return Data::One(self.case(n));
        }
        Data::Variant(
            self.case(n),
            self.payloads.iter().map(|(i, t)| (*i, t.zero())).collect(),
        )
    }

    pub fn ty(&self) -> Ty {
        Ty {
            bit: false,
            lo: 0,
            hi: (self.cases.len() - 1) as i32,
        }
    }
    pub fn case(&self, n: usize) -> Atom {
        Atom {
            tag: Some(self.id),
            ..Atom::literal(n as i32, false)
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Type {
    Enum(std::rc::Rc<Enumeration>),
    Scalar(Ty),
    Array(usize, Box<Type>),
    Optional(Box<Type>),
    Record(String, Vec<(String, Type)>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Source {
    Const(i32),
    // Retained register and logical occurrence. Keep distinct source
    // occurrences distinct for all simplifications before value numbering.
    Reg(u8, usize),
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Atom {
    pub ty: Ty,
    pub source: Source,
    pub tag: Option<usize>,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Data {
    One(Atom),
    Array(Vec<Data>),
    Optional(Atom, Box<Data>),
    Variant(Atom, Vec<(usize, Data)>),
    Record(String, Vec<(String, Data)>),
}

impl Type {
    pub fn from_name(name: &str) -> Option<Self> {
        let (lo, hi) = match name {
            "bool" => return Some(Self::Scalar(BOOL)),
            "i8" => (-128, 127),
            "u8" => (0, 255),
            "i16" => (-32768, 32767),
            "u16" => (0, 65535),
            "i32" => (i32::MIN, i32::MAX),
            _ => return None,
        };
        Some(Self::Scalar(Ty { bit: false, lo, hi }))
    }
    // Shared by diagnostics, counterexample replay and the editor.
    pub fn spelling(&self) -> String {
        match self {
            Type::Scalar(ty) if ty.bit => "bool".into(),
            Type::Scalar(ty) => match (ty.lo, ty.hi) {
                (0, 255) => "u8".into(),
                (-128, 127) => "i8".into(),
                (0, 65535) => "u16".into(),
                (-32768, 32767) => "i16".into(),
                (i32::MIN, i32::MAX) => "i32".into(),
                (lo, hi) => format!("int[{lo}..={hi}]"),
            },
            Type::Record(n, _) => n.clone(),
            Type::Enum(e) => e.name.clone(),
            Type::Array(n, x) => format!("[{}; {n}]", x.spelling()),
            Type::Optional(x) => format!("{}?", x.spelling()),
        }
    }
    fn depth(&self) -> usize {
        match self {
            Self::Scalar(_) => 1,
            Self::Enum(e) => 1 + e.payloads.iter().map(|(_, t)| t.depth()).max().unwrap_or(0),
            Self::Array(_, x) | Self::Optional(x) => 1 + x.depth(),
            Self::Record(_, fields) => 1 + fields.iter().map(|(_, x)| x.depth()).max().unwrap_or(0),
        }
    }
    pub fn size(&self) -> usize {
        match self {
            Self::Scalar(_) => 1,
            Self::Enum(e) => 1 + e.payloads.iter().map(|(_, t)| t.size()).sum::<usize>(),
            Self::Array(n, x) => n * x.size(),
            Self::Optional(x) => 1 + x.size(),
            Self::Record(_, fields) => fields.iter().map(|(_, x)| x.size()).sum(),
        }
    }
    pub fn bounded(self) -> Check<Self> {
        if self.size() == 0 || self.size() > MAX_AGGREGATE || self.depth() > 8 {
            Err("a type needs 1 to 128 scalar fields and at most eight levels".into())
        } else {
            Ok(self)
        }
    }
    pub fn zero(&self) -> Data {
        match self {
            Self::Enum(e) => e.default_case(0),
            Self::Scalar(ty) => Data::One(Atom::literal(0.clamp(ty.lo, ty.hi), ty.bit)),
            Self::Array(n, x) => Data::Array(vec![x.zero(); *n]),
            Self::Optional(x) => Data::Optional(Atom::literal(0, true), Box::new(x.zero())),
            Self::Record(name, x) => Data::Record(
                name.clone(),
                x.iter().map(|(k, t)| (k.clone(), t.zero())).collect(),
            ),
        }
    }
    pub fn instantiate(
        &self,
        name: &str,
        f: &mut impl FnMut(&str, Ty) -> Check<Atom>,
    ) -> Check<Data> {
        match self {
            Self::Enum(e) => {
                let tag = Atom {
                    tag: Some(e.id),
                    ..f(name, e.ty())?
                };
                if e.payloads.is_empty() {
                    return Ok(Data::One(tag));
                }
                let mut fields = Vec::new();
                for (i, t) in &e.payloads {
                    let path = format!("{name}.{}", e.cases[*i]);
                    fields.push((*i, t.instantiate(&path, f)?));
                }
                Ok(Data::Variant(tag, fields))
            }
            Self::Scalar(ty) => Ok(Data::One(f(name, *ty)?)),
            Self::Optional(t) => Ok(Data::Optional(
                f(&format!("{name}.present"), BOOL)?,
                Box::new(t.instantiate(&format!("{name}.payload"), f)?),
            )),
            Self::Array(n, t) => Ok(Data::Array(
                (0..*n)
                    .map(|i| t.instantiate(&format!("{name}[{i}]"), f))
                    .collect::<Check<_>>()?,
            )),
            Self::Record(ty, fields) => Ok(Data::Record(
                ty.clone(),
                fields
                    .iter()
                    .map(|(k, t)| Ok((k.clone(), t.instantiate(&format!("{name}.{k}"), f)?)))
                    .collect::<Check<_>>()?,
            )),
        }
    }
    pub fn accepts(&self, value: &Data) -> Check<()> {
        match (self, value) {
            (Self::Scalar(ty), Data::One(a)) if a.tag.is_none() => a.ty.fits(*ty),
            (Self::Enum(e), Data::One(a)) if e.payloads.is_empty() && a.tag == Some(e.id) => {
                a.ty.fits(e.ty())
            }
            (Self::Enum(e), Data::Variant(a, fields))
                if a.tag == Some(e.id) && fields.len() == e.payloads.len() =>
            {
                a.ty.fits(e.ty())?;
                for ((i, t), (j, x)) in e.payloads.iter().zip(fields) {
                    if i != j {
                        return Err("unexpected variant layout".into());
                    }
                    t.accepts(x)?;
                }
                Ok(())
            }
            (Self::Optional(t), Data::Optional(active, x)) => {
                active.boolean()?;
                t.accepts(x)
            }
            (Self::Array(n, t), Data::Array(xs)) if *n == xs.len() => {
                xs.iter().enumerate().try_for_each(|(i, x)| {
                    t.accepts(x).map_err(|why| format!("element [{i}] — {why}"))
                })
            }
            (Self::Record(name, fields), Data::Record(tag, values))
                if name == tag && fields.len() == values.len() =>
            {
                for ((key, ty), (k, x)) in fields.iter().zip(values) {
                    if k != key {
                        return Err(format!("expected field {key} in {name}"));
                    }
                    ty.accepts(x)
                        .map_err(|why| format!("field {key} — {why}"))?;
                }
                Ok(())
            }
            (Self::Array(n, _), Data::Array(xs)) => Err(format!(
                "incompatible array length — expected {n}, found {}",
                xs.len()
            )),
            (Self::Record(name, _), Data::Record(tag, _)) => Err(format!(
                "incompatible record type — expected '{name}', found '{tag}'"
            )),
            _ => Err("incompatible value type, record or array length".into()),
        }
    }
}

impl Atom {
    pub fn literal(n: i32, bit: bool) -> Self {
        Self {
            ty: if bit {
                BOOL
            } else {
                Ty {
                    bit: false,
                    lo: n,
                    hi: n,
                }
            },
            source: Source::Const(n),
            tag: None,
        }
    }
    pub fn number(self) -> Check<i32> {
        if let Source::Const(x) = self.source {
            Ok(x)
        } else {
            Err("expected a constant".into())
        }
    }
    pub fn integer(self) -> Check<Self> {
        if self.ty.bit || self.tag.is_some() {
            Err("expected an integer".into())
        } else {
            Ok(self)
        }
    }
    pub fn boolean(self) -> Check<Self> {
        self.ty.fits(BOOL)?;
        Ok(self)
    }
}

impl Data {
    pub fn int(n: i32) -> Self {
        Self::One(Atom::literal(n, false))
    }
    pub fn bool(b: bool) -> Self {
        Self::One(Atom::literal(b as i32, true))
    }
    pub fn scalar(&self) -> Check<Atom> {
        if let Self::One(x) = self {
            Ok(*x)
        } else {
            Err("expected a scalar".into())
        }
    }
    pub fn is_like(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::One(x), Self::One(y)) => x.ty.bit == y.ty.bit && x.tag == y.tag,
            (Self::Optional(_, x), Self::Optional(_, y)) => x.is_like(y),
            (Self::Array(x), Self::Array(y)) => x.len() == y.len() && x[0].is_like(&y[0]),
            (Self::Record(x, _), Self::Record(y, _)) => x == y,
            (Self::Variant(a, _), Self::Variant(b, _)) => a.tag == b.tag,
            _ => false,
        }
    }
    pub fn record(ty: &Type, mut pairs: Vec<(String, Self)>) -> Check<Self> {
        let Type::Record(name, fields) = ty else {
            return Err("expected a record type".into());
        };
        if fields.len() != pairs.len() {
            return Err(format!("expected {} fields in {name}", fields.len()));
        }
        let mut values = vec![];
        for (k, t) in fields {
            let at = pairs
                .iter()
                .position(|(key, _)| key == k)
                .ok_or_else(|| format!("missing field {k} in {name}"))?;
            let (key, v) = pairs.remove(at);
            t.accepts(&v)
                .map_err(|why| format!("field {key} — {why}"))?;
            values.push((key, v));
        }
        Ok(Self::Record(name.clone(), values))
    }
    pub fn discriminant(&self) -> Check<Atom> {
        match self {
            Self::One(a) if a.tag.is_some() => Ok(*a),
            Self::Variant(a, _) => Ok(*a),
            _ => Err("match requires an enum value and cases from the same declaration".into()),
        }
    }

    pub fn argument(&self, label: Atom) -> Check<Self> {
        let n = label.number()? as usize;
        if let Self::Variant(a, values) = self {
            if a.tag == label.tag {
                if let Some((_, x)) = values.iter().find(|(i, _)| *i == n) {
                    return Ok(x.clone());
                }
            }
        }
        Err("missing payload for this case".into())
    }
    pub fn field(&self, name: &str) -> Check<&Self> {
        if let Self::Record(_, fields) = self {
            if let Some((_, v)) = fields.iter().find(|(k, _)| k == name) {
                return Ok(v);
            }
        }
        Err(format!("unknown record field '{name}'"))
    }
    pub fn size(&self) -> usize {
        match self {
            Self::One(_) => 1,
            Self::Optional(_, x) => 1 + x.size(),
            Self::Variant(_, xs) => 1 + xs.iter().map(|(_, v)| v.size()).sum::<usize>(),
            Self::Array(xs) => xs.len() * xs[0].size(),
            Self::Record(_, fields) => fields.iter().map(|(_, v)| v.size()).sum(),
        }
    }
    fn depth(&self) -> usize {
        match self {
            Self::One(_) => 1,
            Self::Optional(_, x) => 1 + x.depth(),
            Self::Variant(_, xs) => 1 + xs.iter().map(|(_, v)| v.depth()).max().unwrap_or(0),
            Self::Array(xs) => 1 + xs[0].depth(),
            Self::Record(_, fields) => 1 + fields.iter().map(|(_, v)| v.depth()).max().unwrap_or(0),
        }
    }
    pub fn optional(tag: Atom, value: Self) -> Check<Self> {
        tag.boolean()?;
        if value.size() >= MAX_AGGREGATE || value.depth() >= 8 {
            return Err("optional value exceeds 128 scalar fields or eight levels".into());
        }
        Ok(Self::Optional(tag, Box::new(value)))
    }
    // Never expose the hidden payload of a failed lookup as part of a return.
    // Replace each coordinate with a literal in its inferred interval.
    pub fn neutral(&self) -> Self {
        match self {
            Self::One(x) => Self::One(Atom {
                tag: x.tag,
                ..Atom::literal(0.clamp(x.ty.lo, x.ty.hi), x.ty.bit)
            }),
            Self::Array(xs) => Self::Array(xs.iter().map(Self::neutral).collect()),
            Self::Optional(_, v) => Self::Optional(Atom::literal(0, true), Box::new(v.neutral())),
            Self::Variant(a, fields) => Self::Variant(
                Atom {
                    tag: a.tag,
                    ..Atom::literal(0.clamp(a.ty.lo, a.ty.hi), false)
                },
                fields.iter().map(|(n, x)| (*n, x.neutral())).collect(),
            ),
            Self::Record(k, fs) => Self::Record(
                k.clone(),
                fs.iter()
                    .map(|(name, v)| (name.clone(), v.neutral()))
                    .collect(),
            ),
        }
    }
    pub fn array(xs: Vec<Self>) -> Check<Self> {
        if xs.is_empty()
            || xs.len() > MAX_AGGREGATE
            || xs[0].depth() >= 8
            || xs.len() * xs[0].size() > MAX_AGGREGATE
        {
            return Err("array needs 1 to 128 scalar fields and at most eight levels".into());
        }
        if !xs.iter().all(|v| v.is_like(&xs[0])) {
            return Err("array elements differ in type".into());
        }
        Ok(Self::Array(xs))
    }
    pub fn repeat(self, n: usize) -> Check<Self> {
        if n > MAX_AGGREGATE || n * self.size() > MAX_AGGREGATE {
            return Err("array exceeds 128 scalar fields".into());
        }
        Self::array(vec![self; n])
    }
    // Record the guards on actual writer registers, never on a name or
    // on a byte offset. A nested presence flag is itself a payload.
    pub fn record_writers(&self, p: &mut Program, tags: &mut Vec<(usize, i32)>) -> Check<()> {
        let reg = |a: &Atom| match a.source {
            Source::Reg(i, _) => Ok(usize::from(i)),
            Source::Const(_) => Err("expected a stored value"),
        };
        match self {
            Self::One(a) => {
                if !tags.is_empty() {
                    p.payloads.insert(reg(a)?, tags.clone());
                }
            }
            Self::Variant(tag, fields) => {
                let k = reg(tag)?;
                if !tags.is_empty() {
                    p.payloads.insert(k, tags.clone());
                }
                for (n, item) in fields {
                    tags.push((k, *n as i32));
                    item.record_writers(p, tags)?;
                    tags.pop();
                }
            }
            Self::Optional(tag, payload) => {
                let k = reg(tag)?;
                if !tags.is_empty() {
                    p.payloads.insert(k, tags.clone());
                }
                tags.push((k, 1));
                payload.record_writers(p, tags)?;
                tags.pop();
            }
            Self::Array(xs) => {
                for x in xs {
                    x.record_writers(p, tags)?;
                }
            }
            Self::Record(_, fields) => {
                for (_, v) in fields {
                    v.record_writers(p, tags)?;
                }
            }
        }
        Ok(())
    }

    pub fn atoms(&self) -> Vec<Atom> {
        let mut out = vec![];
        self.flatten(&mut out);
        out
    }
    fn flatten(&self, out: &mut Vec<Atom>) {
        match self {
            Self::One(a) => out.push(*a),
            Self::Optional(tag, x) => {
                out.push(*tag);
                x.flatten(out);
            }
            Self::Array(xs) => xs.iter().for_each(|x| x.flatten(out)),
            Self::Variant(tag, fields) => {
                out.push(*tag);
                for (_, v) in fields {
                    v.flatten(out);
                }
            }
            Self::Record(_, xs) => xs.iter().for_each(|(_, v)| v.flatten(out)),
        }
    }
}
