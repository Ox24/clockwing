"""Symbolic execution of Clockwing's closed subset of WebAssembly.

Validate the binary before inspecting it. No instantiation or guest execution.
All computations are fixed-width bit vectors. Functions have no calls, loops,
branch targets, nonempty block types or inaccessible mutable globals.
"""
from dataclasses import dataclass
from operator import add, and_, eq, ge, gt, le, lt, mul, ne, or_, sub, truediv

import wasmtime
import z3 as z


# Magic, version, four exact types, function declarations, one private fixed
# page and named exports. No other sections except code and one data segment.
PREFIX = bytes.fromhex("""
00 61 73 6d 01 00 00 00
01 1a 04 60 02 7f 7f 01 7f 60 01 7f 01 7f
60 05 7f 7f 7f 7f 7f 01 7f 60 01 7f 01 7e
03 06 05 00 01 02 01 03
05 04 01 01 01 01
07 25 05 03 70 75 74 00 00 03 67 65 74 00 01
05 62 65 67 69 6e 00 02 06 66 69 6e 69 73 68 00 03 04 77 6f 72 64 00 04
""")
FUNCTIONS = ("put", "get", "begin", "finish", "word")
COMPARE = {0x46: eq, 0x47: ne, 0x48: lt, 0x49: z.ULT, 0x4a: gt, 0x4b: z.UGT,
           0x4c: le, 0x4e: ge, 0x4f: z.UGE, 0x53: lt, 0x55: gt, 0x56: z.UGT}
ARITHMETIC = {0x71: and_, 0x72: or_, 0x74: lambda x, y: x << (y & 31),
              0x7c: add, 0x7d: sub, 0x7e: mul, 0x7f: truediv}
MEMORY = {0x28: 4, 0x2d: 1, 0x36: 4, 0x3a: 1}
SIMPLE = {0x0f, 0x1b, 0x45, 0xa7, 0xac, 0xad} | COMPARE.keys() | ARITHMETIC.keys()


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


class Reader:
    def __init__(self, data):
        self.data, self.pos = data, 0

    def take(self, n):
        self.pos += n
        require(self.pos <= len(self.data), "incomplete binary")
        return self.data[self.pos-n:self.pos]

    def byte(self):
        return self.take(1)[0]

    def leb(self, signed=False):
        result = 0
        # The core validator checks the high bits and the width of immediates.
        for shift in range(0, 70, 7):
            b = self.byte()
            result |= (b & 127) << shift
            if b < 128:
                return result - (1 << (shift+7)) if signed and b & 64 else result
        raise ValueError("invalid LEB128")

    def block(self):
        return Reader(self.take(self.leb()))

    def done(self):
        require(self.pos == len(self.data), "unexpected trailing bytes")

    def sequence(self, depth=0):
        require(depth <= 8, "nesting outside validation subset")
        code = []
        while True:
            op = self.byte()
            if op in (5, 11):
                return code, op
            if op == 4:
                require(self.byte() == 0x40, "expected empty block type")
                yes, end = self.sequence(depth+1)
                no = []
                if end == 5:
                    no, end = self.sequence(depth+1)
                require(end == 11, "expected end")
                code.append((op, (yes, no)))
            elif op in MEMORY:
                self.leb()  # Alignment hint. All operations are non-atomic.
                code.append((op, self.leb()))
            elif op in (0x20, 0x21, 0x41, 0x42):
                code.append((op, self.leb(signed=op in (0x41, 0x42))))
            elif op in SIMPLE:
                code.append((op, None))
            else:
                raise ValueError(f"unsupported instruction 0x{op:02x}")

    def function(self, expected):
        r = self.block()
        require(r.leb() == len(expected), "unexpected local declarations")
        for count, kind in expected:
            require((r.leb(), r.byte()) == (count, kind), "unexpected local type or count")
        code, end = r.sequence()
        require(end == 11, "missing function end")
        r.done()
        return code


@dataclass
class Module:
    functions: dict
    initial: bytes
    slots: int

    @classmethod
    def parse(cls, data, slots):
        require(len(data) <= 65536, "module outside size limit")
        wasmtime.Module.validate(wasmtime.Engine(), data)
        r = Reader(data)
        require(r.take(len(PREFIX)) == PREFIX and r.byte() == 10, "unexpected module header")
        code = r.block()
        require(code.leb() == 5, "expected five bodies")
        locals_ = [[], [], [(slots, 0x7f), (1, 0x7e)], [(1, 0x7e)], []]
        bodies = {name: code.function(locals_[i]) for i, name in enumerate(FUNCTIONS)}
        code.done()
        require(r.byte() == 11, "data segment missing")
        d = r.block()
        require(d.take(5) == bytes([1, 0, 65, 0, 11]), "unexpected data segment")
        initial = d.take(d.leb())
        d.done()
        r.done()
        return cls(bodies, initial, slots)


def bv(n, bits=32):
    return z.BitVecVal(n, bits)


def flag(test):
    return z.If(test, bv(1), bv(0))


def choose(guard, yes, no):
    if z.is_true(guard):
        return yes
    if z.is_false(guard) or z.eq(yes, no):
        return no
    return z.If(guard, yes, no)


class Execution:
    """One call. Guards predicate every side effect, including returns.

    Use a symbolic byte array for indexed ABI calls and explicit byte variables
    for scans. Scan loads and stores must have statically known addresses below
    the table, so an accepted function cannot write through to the CWV1 image.
    """
    def __init__(self, module, name, args, memory, meter=None):
        self.meter = meter
        self.memory = memory
        self.array = not isinstance(memory, list)
        self.traps = []
        self.locals = list(args)
        if name == "begin":
            self.locals += [bv(0)] * module.slots
        if name in ("begin", "finish"):
            self.locals.append(bv(0, 64))
        self.result = bv(0, 64 if name == "word" else 32)
        self.block(module.functions[name], z.BoolVal(True), top=True)

    def transfer(self, op, offset, stack, live):
        value = stack.pop() if op in (0x36, 0x3a) else None
        # Address addition for a memarg must not wrap at 2^32.
        wide = z.simplify(z.ZeroExt(32, stack.pop()) + offset)
        width = MEMORY[op]
        if self.array:
            self.traps.append(z.And(live, z.UGT(wide, 65536-width)))
            start = z.Extract(31, 0, wide)
        else:
            require(z.is_bv_value(wide), "indirect scan memory access")
            start = wide.as_long()
            require(start + width <= len(self.memory), "scan address outside working set")
        if value is None:
            bs = [self.memory[start+i] for i in range(width)]
            stack.append(z.ZeroExt(24, bs[0]) if width == 1 else z.Concat(*reversed(bs)))
        else:
            for i in range(width):
                addr = start + i
                b = z.Extract(8*i+7, 8*i, value)
                if self.array:
                    self.memory = choose(live, z.Store(self.memory, addr, b), self.memory)
                else:
                    self.memory[addr] = choose(live, b, self.memory[addr])

    def block(self, code, live, top=False):
        stack = []
        for i, (op, arg) in enumerate(code):
            # Record the operation guard before any effect or return. The
            # parsed sequence omits the else and end delimiters.
            if self.meter is not None:
                self.meter.append(live)
            if op == 4:
                cond = stack.pop() != 0
                require(not stack, "nonempty stack under condition")
                yes, no = arg
                a = self.block(yes, z.And(live, cond))
                b = self.block(no, z.And(live, z.Not(cond)))
                live = z.simplify(z.Or(a, b))
            elif op == 0x0f:
                require(len(stack) == 1 and i+1 == len(code), "unsupported return position")
                self.result = choose(live, stack.pop(), self.result)
                return z.BoolVal(False)
            elif op == 0x1b:
                cond, no, yes = stack.pop(), stack.pop(), stack.pop()
                stack.append(z.If(cond != 0, yes, no))
            elif op == 0x20:
                stack.append(self.locals[arg])
            elif op == 0x21:
                # A function-level assignment dominates every subsequent
                # read. Paths that have returned can no longer read locals.
                # Inside an if the untaken arm still needs the old value.
                value = stack.pop()
                self.locals[arg] = value if top else choose(live, value, self.locals[arg])
            elif op in MEMORY:
                self.transfer(op, arg, stack, live)
            elif op in (0x41, 0x42):
                stack.append(bv(arg, 32 if op == 0x41 else 64))
            elif op == 0x45:
                stack.append(flag(stack.pop() == 0))
            elif op in COMPARE:
                b, a = stack.pop(), stack.pop()
                stack.append(flag(COMPARE[op](a, b)))
            elif op in ARITHMETIC:
                b, a = stack.pop(), stack.pop()
                if op == 0x7f:
                    self.traps.append(z.And(live, z.Or(b == 0, z.And(a == -(1 << 63), b == -1))))
                stack.append(ARITHMETIC[op](a, b))
            elif op == 0xa7:
                stack.append(z.Extract(31, 0, stack.pop()))
            elif op == 0xac:
                stack.append(z.SignExt(32, stack.pop()))
            elif op == 0xad:
                stack.append(z.ZeroExt(32, stack.pop()))
            else:
                raise ValueError("missing instruction semantics")
        if top:
            require(len(stack) == 1, "wrong function result count")
            self.result = choose(live, stack.pop(), self.result)
        require(not stack, "unbalanced stack")
        return live
