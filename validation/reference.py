"""Independent CWV1 decoder and one-step transaction relation.

Read the objectWords literal from a separately checked Timing.lean. Do not
evaluate a Lean file here. The expected program never comes from guest code.
"""
import json
import re
import struct
import z3 as z


def check(ok, msg="invalid CWV1 reference"):
    if not ok:
        raise ValueError(msg)


def number(n):
    return z.BitVecVal(n, 32)


def boolean(b):
    return z.If(b, number(1), number(0))


def bytes_of(x, size):
    return [z.Extract(8*i+7, 8*i, x) for i in range(size)]


def read(image, index, size=4):
    if size == 1:
        return z.ZeroExt(24, image[index])
    return z.Concat(*image[index:index+size][::-1])


def field(table, at, size, limit, lo, hi, seed=None):
    check(at + size <= limit and lo <= hi)
    check(size != 1 or (lo, hi) == (0, 1))
    check(seed is None or lo <= seed <= hi)
    check(all(at + size <= start or start + entry[0] <= at for start, entry in table.items()))
    table[at] = (size, lo, hi, seed)


class Program:
    def __init__(self, timing):
        matches = re.findall(rb"^def objectWords : List Nat := (\[[0-9, ]+\])\r?$", timing, re.M)
        check(len(matches) == 1, "expected exactly one generated objectWords literal")
        words = json.loads(matches[0])
        check(11 <= len(words) <= 1031 and all(0 <= n < 2**32 for n in words))
        magic, period, phase, self.deadline, self.fresh, self.commit, self.n = words[:7]
        check(magic == 0x31565743 and len(words) == 7 + 4*self.n)
        check(phase < period and 0 < self.commit <= self.deadline <= period and self.fresh > 0)
        self.words = struct.pack(f"<{len(words)}I", *words)
        self.records = list(struct.iter_unpack("<4B3i", self.words[28:]))
        self.inputs, self.states, self.outputs, writes = {}, {}, {}, {}
        self.initial = bytearray(528)
        self.clock = self.work = None
        for i, (op, a, b, c, lo, hi, seed) in enumerate(self.records):
            if op == 13:
                check(i == a == b == c == 0 and 0 <= lo <= hi < self.deadline)
                self.clock, self.work = lo, seed % 2**32
                check(self.commit <= self.work <= self.deadline - self.clock)
                for pos, low, high in [(56, 0, 1), (60, -2**31, 2**31-1)]:
                    field(self.states, pos, 4, 64, low, high, 0)
                    field(writes, pos, 4, 64, low, high)
            elif op in (1, 2):
                check(b == c == seed == 0)
                field(self.inputs, a, 1 if op == 1 else 4, 128, lo, hi)
            elif op == 3:
                check(b == c == 0)
                field(self.states, 4*a, 4, 64, lo, hi, seed)
                struct.pack_into("<i", self.initial, 384+4*a, seed)
            elif op == 4:
                check(a == b == c == hi == seed == 0)
            elif op == 7:
                check(b < i and c == seed == 0)
                field(writes, 4*a, 4, 64, lo, hi)
            elif op in (8, 9):
                check(b < i and c == 0)
                field(self.outputs, a, 1 if op == 8 else 4, 128, lo, hi, seed)
                struct.pack_into("<B" if op == 8 else "<i", self.initial, 128+a, seed)
            else:
                check(a < i and lo == hi == seed == 0)
                if op in (5, 10, 11, 12):
                    check(b == c == 0)
                elif op == 6:
                    check(b < i and c < i)
                else:
                    check(16 <= op <= 29 and b < i and c == 0)
        check(self.outputs and writes == {k: (*v[:3], None) for k, v in self.states.items()})

    def expected_data(self):
        return bytes(self.initial) + self.words


def binary(op, x, y):
    if 16 <= op <= 19:
        if op == 19:
            # Truncation toward zero on signed operands. Compute in a width
            # that also holds +2147483648, then reject this overflow case.
            q = z.SignExt(32, x) / z.SignExt(32, y)
            return z.Extract(31, 0, q), z.Or(y == 0, z.And(x == -2147483648, y == -1))
        # Compare a mathematical-width intermediate with the sign extension
        # of its low 32 bits. The extra bits suffice for the product.
        a, b = z.SignExt(32, x), z.SignExt(32, y)
        full = {16: a+b, 17: a-b, 18: a*b}[op]
        value = z.Extract(31, 0, full)
        return value, z.SignExt(32, value) != full
    if op in (20, 28):
        return z.If(x <= y, x, y), z.BoolVal(False)
    if op in (21, 29):
        return z.If(x >= y, x, y), z.BoolVal(False)
    test = {22: x == y, 23: x != y, 24: x < y, 25: x <= y, 26: x > y, 27: x >= y}
    return boolean(test[op]), z.BoolVal(False)


class Spec:
    """Reference step including first-failure priority, handoff and restart."""
    def __init__(self, program, image, state, stamp, elapsed):
        expected, received, valid, age, start = stamp
        status = z.If(valid != 1, number(1), z.If(received != expected, number(2), number(0)))
        self.invariant = []
        regs, staged = [], {}
        for op, a, b, c, lo, hi, seed in program.records:
            fault, condition = 0, z.BoolVal(False)
            if op == 13:
                # The 33rd bit makes even a matching wrapped pair fail.
                value = start
                active, previous = read(state, 56), read(state, 60)
                gap = z.ZeroExt(1, previous) + 1 != z.ZeroExt(1, expected)
                status = z.If(z.And(status == 0, active != 0, gap), number(2), status)
                fault, condition = 6, z.UGT(start, program.clock)
                for pos, val in [(56, number(1)), (60, expected)]:
                    for i, byte in enumerate(bytes_of(val, 4)):
                        staged[384+pos+i] = byte
            elif op in (1, 2):
                value = read(image, a, 1 if op == 1 else 4)
                fault, condition = 3, z.Or(value < lo, value > hi)
            elif op == 3:
                value = read(state, 4*a)
            elif op == 4:
                value = number(lo)
            elif op == 5:
                value = 1 - regs[a]
            elif op == 6:
                value = z.If(regs[a] == 1, regs[b], regs[c])
            elif op in (7, 8, 9):
                value = regs[b]
                self.invariant.append(z.And(value >= lo, value <= hi))
                offset = 384 + 4*a if op == 7 else 128 + a
                for i, byte in enumerate(bytes_of(value, 1 if op == 8 else 4)):
                    staged[offset+i] = byte
            elif op in (10, 11, 12):
                value = number(0)
                fault, condition = {10: 5, 11: 9, 12: 10}[op], regs[a] != 1
            else:
                value, condition = binary(op, regs[a], regs[b])
                fault = 4
            if fault:
                status = z.If(z.And(status == 0, condition), number(fault), status)
            regs.append(value)

        # 34 bits cover the sum of three u32 values. The difference is only
        # observed after the elapsed >= start check. No signed time arithmetic.
        end = z.ZeroExt(2, elapsed) + program.commit
        expired = z.UGT(end + z.ZeroExt(2, age) - z.ZeroExt(2, start), program.fresh)
        late = z.UGT(end, program.deadline)
        if program.work is not None:
            late = z.Or(late, z.UGT(end - z.ZeroExt(2, start), program.work))
        time = z.If(z.ULT(elapsed, start), number(6),
                    z.If(late, number(7),
                         z.If(expired, number(8), number(0))))
        self.status = z.If(status == 0, time, status)
        self.final = {}
        for address in [*range(128, 256), *range(384, 448)]:
            seed = z.BitVecVal(program.initial[address], 8)
            self.final[address] = z.If(self.status == 0, staged.get(address, seed), seed)
