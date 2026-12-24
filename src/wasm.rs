//! Direct, dependency-free WebAssembly emitter for admitted programs.
//! One private 64 KiB memory, no imports, loops, calls, tables or growth.
//! All words and locals use integer types. Every instruction in the scan is
//! emitted once. See docs/wasm.md for the ABI and the independent checker.
use crate::{
    core::{Bin, Fault, Op, CLOCK_ACTIVE, CLOCK_JOB},
    words, Check, Profile, Program,
};

// All addresses in the private memory are bytes. Input writes and observer
// reads are range checked. Only the guest can mutate its staged buffers.
const INPUT: u32 = 0;
const OUTPUT: u32 = 128;
const STAGED: u32 = 256;
const STATE: u32 = 384;
const NEXT: u32 = 448;
const PENDING: u32 = 512;
const FAULT: u32 = 516;
const AGE: u32 = 520;
const START: u32 = 524;
const TABLE: u32 = 528;
const I32: u8 = 0x7f;
const I64: u8 = 0x7e;

#[derive(Default)]
struct Code(Vec<u8>);
impl Code {
    fn byte(&mut self, byte: u8) {
        self.0.push(byte)
    }
    fn raw(&mut self, bytes: &[u8]) {
        self.0.extend_from_slice(bytes)
    }
    fn unsigned(&mut self, mut n: u32) {
        while n >= 128 {
            self.byte((n as u8) | 128);
            n >>= 7;
        }
        self.byte(n as u8);
    }
    fn signed(&mut self, mut n: i64) {
        loop {
            let b = (n & 127) as u8;
            n >>= 7;
            let last = (n == 0 && b & 64 == 0) || (n == -1 && b & 64 != 0);
            self.byte(if last { b } else { b | 128 });
            if last {
                break;
            }
        }
    }
    fn blob(&mut self, data: &[u8]) {
        self.unsigned(data.len() as u32);
        self.raw(data);
    }
    fn section(&mut self, id: u8, data: Code) {
        self.byte(id);
        self.blob(&data.0);
    }
    fn int(&mut self, n: i32) {
        self.byte(0x41);
        self.signed(n as i64);
    }
    fn wide(&mut self, n: i64) {
        self.byte(0x42);
        self.signed(n);
    }
    fn get(&mut self, i: u32) {
        self.byte(0x20);
        self.unsigned(i)
    }
    fn set(&mut self, i: u32) {
        self.byte(0x21);
        self.unsigned(i)
    }
    fn load(&mut self, addr: u32, byte: bool) {
        self.int(addr as i32);
        self.raw(&[if byte { 0x2d } else { 0x28 }, 0, 0]);
    }
    fn store(&mut self, byte: bool) {
        self.raw(&[if byte { 0x3a } else { 0x36 }, 0, 0]);
    }
    fn assign(&mut self, at: u32, value: i32) {
        self.int(at as i32);
        self.int(value);
        self.store(false);
    }
    fn argument(&mut self, at: u32, local: u32) {
        self.int(at as i32);
        self.get(local);
        self.store(false);
    }
    fn when(&mut self) {
        self.raw(&[0x04, 0x40]);
    }
    fn end(&mut self) {
        self.byte(0x0b);
    }
    fn refuse(&mut self) {
        self.when();
        self.int(-1);
        self.byte(0x0f);
        self.end();
    }
    /// In begin, record the first fault and return with a pending transaction.
    fn reject(&mut self, f: Fault) {
        self.when();
        self.assign(FAULT, f as i32);
        self.int(0);
        self.byte(0x0f);
        self.end();
    }
    fn input_index(&mut self) {
        self.get(0);
        self.int(128);
        self.byte(0x4f);
        self.refuse();
    }
    fn operands(&mut self, a: u32, b: u32) {
        self.get(a);
        self.get(b);
    }
    fn binary(&mut self, bin: Bin, a: u32, b: u32, temp: u32) {
        match bin {
            // Widen before arithmetic. Two signed i32 operands fit every
            // intermediate, including MIN / -1, in signed i64.
            Bin::Add | Bin::Sub | Bin::Mul | Bin::Div => {
                if bin == Bin::Div {
                    self.get(b);
                    self.byte(0x45);
                    self.reject(Fault::Arithmetic);
                }
                self.get(a);
                self.byte(0xac);
                self.get(b);
                self.byte(0xac);
                self.byte(match bin {
                    Bin::Add => 0x7c,
                    Bin::Sub => 0x7d,
                    Bin::Mul => 0x7e,
                    _ => 0x7f,
                });
                self.set(temp);
                self.get(temp);
                self.wide(i32::MIN as i64);
                self.byte(0x53);
                self.get(temp);
                self.wide(i32::MAX as i64);
                self.byte(0x55);
                self.byte(0x72);
                self.reject(Fault::Arithmetic);
                self.get(temp);
                self.byte(0xa7);
            }
            Bin::Min | Bin::Max => {
                self.operands(a, b);
                self.operands(a, b);
                self.byte(if bin == Bin::Min { 0x48 } else { 0x4a });
                self.byte(0x1b);
            }
            op => {
                self.operands(a, b);
                self.byte(match op {
                    Bin::Eq => 0x46,
                    Bin::Ne => 0x47,
                    Bin::Lt => 0x48,
                    Bin::Le => 0x4c,
                    Bin::Gt => 0x4a,
                    Bin::Ge => 0x4e,
                    Bin::And => 0x71,
                    Bin::Or => 0x72,
                    _ => unreachable!(),
                });
            }
        }
    }
}

// Five i32 arguments precede the instruction slots in begin.
fn reg(k: u8) -> u32 {
    5 + k as u32
}
fn committed_cells(p: &Program) -> impl Iterator<Item = u32> {
    let tail = if p.clock().is_some() {
        [CLOCK_ACTIVE, CLOCK_JOB].as_slice()
    } else {
        &[]
    };
    (0..p.states.len() as u32).chain(tail.iter().map(|&i| i as u32))
}
fn begin(p: &Program, h: &Profile) -> Code {
    let n = p.code.len() as u32;
    let mut c = Code::default();
    c.byte(2);
    c.unsigned(n);
    c.raw(&[I32, 1, I64]);
    c.load(PENDING, false);
    c.refuse();
    c.assign(PENDING, 1);
    c.assign(FAULT, 0);
    c.argument(AGE, 3);
    c.argument(START, 4);
    c.get(2);
    c.int(1);
    c.byte(0x47);
    c.reject(Fault::Invalid);
    c.operands(0, 1);
    c.byte(0x47);
    c.reject(Fault::Sequence);
    for (i, &op) in p.code.iter().enumerate() {
        let here = 5 + i as u32;
        match op {
            Op::Clock(j) => {
                c.load(STATE + 4 * CLOCK_ACTIVE as u32, false);
                c.when();
                c.load(STATE + 4 * CLOCK_JOB as u32, false);
                c.int(-1);
                c.byte(0x46); // The prior generation cannot wrap.
                c.load(STATE + 4 * CLOCK_JOB as u32, false);
                c.byte(0xad); // zero-extend, add, then take the low word
                c.wide(1);
                c.byte(0x7c);
                c.byte(0xa7);
                c.get(0);
                c.byte(0x47);
                c.byte(0x72);
                c.reject(Fault::Sequence);
                c.end();
                c.get(4);
                c.int(j.min(h.jitter) as i32);
                c.byte(0x4b); // snapshot offset above the admitted jitter
                c.reject(Fault::Clock);
                c.assign(NEXT + 4 * CLOCK_ACTIVE as u32, 1);
                c.argument(NEXT + 4 * CLOCK_JOB as u32, 0);
                c.get(4);
            }
            Op::Input(q) => {
                c.load(INPUT + q.at as u32, q.bit);
                c.set(here);
                c.get(here);
                c.int(q.low);
                c.byte(0x48);
                c.get(here);
                c.int(q.high);
                c.byte(0x4a);
                c.byte(0x72);
                c.reject(Fault::Input);
                continue;
            }
            Op::Old(k) => c.load(STATE + 4 * k as u32, false),
            Op::Const(v) => c.int(v),
            Op::Not(k) => {
                c.get(reg(k));
                c.byte(0x45);
            }
            Op::Binary(b, l, r) => c.binary(b, reg(l), reg(r), 5 + n),
            Op::Select(test, t, f) => {
                c.operands(reg(t), reg(f));
                c.get(reg(test));
                c.byte(0x1b);
            }
            Op::Next(k, r) => {
                c.argument(NEXT + 4 * k as u32, reg(r));
                c.get(reg(r));
            }
            Op::Write(q, r) => {
                c.int((STAGED + q.at as u32) as i32);
                c.get(reg(r));
                c.store(q.bit);
                c.load(STAGED + q.at as u32, q.bit);
            }
            Op::Require(r) | Op::Ensure(r) | Op::Assert(r) => {
                c.get(reg(r));
                c.byte(0x45);
                c.reject(match op {
                    Op::Require(_) => Fault::Precondition,
                    Op::Ensure(_) => Fault::Postcondition,
                    _ => Fault::Assertion,
                });
                // Function-local i32 slots are initialized to zero.
                continue;
            }
        }
        c.set(here);
    }
    c.int(0);
    c.end();
    c
}

fn finish(p: &Program, h: &Profile) -> Code {
    let mut c = Code::default();
    c.raw(&[1, 1, I64]); // local 1 is the end of the reserved tail
    c.load(PENDING, false);
    c.byte(0x45);
    c.refuse();
    c.assign(PENDING, 0);
    c.load(FAULT, false);
    c.byte(0x45);
    c.when();
    c.get(0);
    c.load(START, false);
    c.byte(0x49); // unsigned elapsed < start
    c.when();
    c.assign(FAULT, Fault::Clock as i32);
    c.byte(0x05);
    c.get(0);
    c.byte(0xad);
    c.wide(h.commit as i64);
    c.byte(0x7c);
    c.set(1);
    c.get(1);
    c.wide(p.deadline as i64);
    c.byte(0x56);
    if p.clock().is_some() {
        c.get(1);
        c.load(START, false);
        c.byte(0xad);
        c.byte(0x7d); // end of reserved tail minus snapshot
        c.wide(crate::analyze(p, h).cost);
        c.byte(0x56);
        c.byte(0x72); // miss either limit
    }
    c.when();
    c.assign(FAULT, Fault::Late as i32);
    c.byte(0x05);
    c.get(1);
    c.load(START, false);
    c.byte(0xad);
    c.byte(0x7d);
    c.load(AGE, false);
    c.byte(0xad);
    c.byte(0x7c);
    c.wide(p.fresh as i64);
    c.byte(0x56);
    c.when();
    c.assign(FAULT, Fault::Stale as i32);
    c.end();
    c.end();
    c.end();
    c.end();
    // Every declared output and state cell has one writer. Unmapped bytes
    // are always zero. A rejected candidate can never leak staged data.
    c.load(FAULT, false);
    c.byte(0x45);
    c.when();
    for (_, q) in &p.outputs {
        c.int((OUTPUT + q.at as u32) as i32);
        c.load(STAGED + q.at as u32, q.bit);
        c.store(q.bit);
    }
    for i in committed_cells(p) {
        c.int((STATE + 4 * i) as i32);
        c.load(NEXT + 4 * i, false);
        c.store(false);
    }
    c.byte(0x05);
    for (_, q) in &p.outputs {
        c.int((OUTPUT + q.at as u32) as i32);
        c.int(q.read(&p.fallback));
        c.store(q.bit);
    }
    for i in committed_cells(p) {
        c.assign(STATE + 4 * i, p.initial[i as usize]);
    }
    c.end();
    c.load(FAULT, false);
    c.end();
    c
}

fn put() -> Code {
    let mut c = Code::default();
    c.byte(0);
    c.input_index();
    c.get(1);
    c.int(255);
    c.byte(0x4b);
    c.refuse();
    c.get(0);
    c.get(1);
    c.store(true);
    c.int(0);
    c.end();
    c
}
fn get() -> Code {
    let mut c = Code::default();
    c.byte(0);
    c.input_index();
    c.get(0);
    c.raw(&[0x2d, 0]);
    c.unsigned(OUTPUT);
    c.end();
    c
}
fn word(len: u32) -> Code {
    let mut c = Code::default();
    c.byte(0);
    c.get(0);
    c.int(len as i32);
    c.byte(0x4f);
    c.when();
    c.wide(-1);
    c.byte(0x0f);
    c.end();
    c.get(0);
    c.int(2);
    c.byte(0x74);
    c.raw(&[0x28, 2]);
    c.unsigned(TABLE);
    c.byte(0xad);
    c.end();
    c
}

/// Encode a closed WebAssembly module directly from the checked IR. The
/// word table is an inspectable copy. Generated instructions execute directly.
pub fn wasm(p: &Program, h: &Profile) -> Check<Vec<u8>> {
    let table = words(p, h)?;
    let mut module = Code(vec![0, 97, 115, 109, 1, 0, 0, 0]);
    let mut types = Code(vec![4]);
    for (count, result) in [(2, I32), (1, I32), (5, I32), (1, I64)] {
        types.raw(&[0x60, count]);
        for _ in 0..count {
            types.byte(I32);
        }
        types.raw(&[1, result]);
    }
    module.section(1, types);
    module.section(3, Code(vec![5, 0, 1, 2, 1, 3]));
    module.section(5, Code(vec![1, 1, 1, 1])); // one page, minimum = maximum
    let mut exports = Code(vec![5]);
    for (i, name) in ["put", "get", "begin", "finish", "word"].iter().enumerate() {
        exports.blob(name.as_bytes());
        exports.raw(&[0, i as u8]);
    }
    module.section(7, exports);
    let mut code = Code(vec![5]);
    for function in [
        put(),
        get(),
        begin(p, h),
        finish(p, h),
        word(table.len() as u32),
    ] {
        code.blob(&function.0);
    }
    module.section(10, code);
    let mut initial = vec![0; TABLE as usize];
    initial[OUTPUT as usize..STAGED as usize].copy_from_slice(&p.fallback);
    for (i, n) in p.initial.iter().enumerate() {
        let offset = STATE as usize + 4 * i;
        initial[offset..offset + 4].copy_from_slice(&n.to_le_bytes());
    }
    for n in table {
        initial.extend(n.to_le_bytes());
    }
    let mut data = Code(vec![1, 0, 0x41, 0, 0x0b]);
    data.blob(&initial);
    module.section(11, data);
    Ok(module.0)
}
