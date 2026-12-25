//! Number only register expressions from opt-in helpers. The table exists
//! during compilation. There is no runtime cache or cross-activation state.
use super::{Atom, Data, Op, Source};

#[derive(PartialEq, Eq)]
struct Key {
    owner: usize,
    function: usize,
    arguments: Vec<Source>,
}

#[derive(Default)]
pub(super) struct Numbering {
    keys: Vec<Key>,
    values: Vec<(usize, Op, u8)>,
    pub(super) context: Context,
}

#[derive(Default, Clone, Copy)]
pub(super) struct Context {
    owner: usize,
    key: Option<usize>,
}

impl Numbering {
    pub(super) fn enter(
        &mut self,
        owner: Option<usize>,
        function: usize,
        shared: bool,
        guard: Atom,
        args: &[Data],
    ) -> Context {
        let previous = self.context;
        let owner = owner.unwrap_or(previous.owner);
        let key = shared.then(|| {
            let arguments = std::iter::once(guard.source)
                .chain(args.iter().flat_map(Data::atoms).map(|a| a.source))
                .collect();
            let key = Key {
                owner,
                function,
                arguments,
            };
            self.keys.iter().position(|k| k == &key).unwrap_or_else(|| {
                self.keys.push(key);
                self.keys.len() - 1
            })
        });
        self.context = Context { owner, key };
        previous
    }

    /// The caller has already checked operand types and may only pass earlier
    /// registers. Numbering is deliberately syntactic, even for addition.
    pub(super) fn lookup(&mut self, op: Op, pc: usize) -> Option<u8> {
        let key = self.context.key?;
        if !matches!(
            op,
            Op::Const(_) | Op::Not(_) | Op::Binary(..) | Op::Select(..)
        ) {
            return None;
        }
        if let Some((_, _, prior)) = self
            .values
            .iter()
            .find(|(k, inst, _)| *k == key && *inst == op)
        {
            return Some(*prior);
        }
        // An unsuccessful lookup at slot 256 is rejected by emit. A hit
        // is still possible at the register limit.
        if let Ok(index) = u8::try_from(pc) {
            self.values.push((key, op, index));
        }
        None
    }
}
