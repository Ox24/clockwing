# Ordered folds

A `fold` carries one value through an array or a bounded integer range. The type after `with` applies to the initial value and every update. The result is the last value carried. A fold does not carry state across calls.

[Trace the arithmetic](https://ox24.github.io/clockwing/editor.html?example=decimal&panel=trace) · [Test an optional record](https://ox24.github.io/clockwing/editor.html?example=cheapest&panel=tests) · [Check a 128-position range](https://ox24.github.io/clockwing/editor.html?example=advance&panel=timing)

## Order is part of the program

Read a four-digit input from left to right. Multiplying the previous value by ten gives each digit its place. The postcondition uses an independent formula for the same number.

```clockwing
type Digit = int[0..=9];

fn decimal(digits: [Digit; 4]) -> int[0..=9999]
    ensures { result == digits[0] * 1000 + digits[1] * 100 + digits[2] * 10 + digits[3] }
{
    return fold d in digits with value: int[0..=9999] = 0 { 10 * value + d };
}

entry decimal sporadic 500us deadline 78us fallback 0;
```

```sh
clockwing trace projects/fold/decimal.cw 'decimal([1,0,9,3])'
clockwing check projects/fold/decimal.cw profiles/local.host
clockwing verify projects/fold/decimal.cw
```

| Next digit | Value after this step | Possible range |
|---|---:|---:|
| Initial value | 0 | 0 |
| 1 | 1 | 0 to 9 |
| 0 | 10 | 0 to 99 |
| 9 | 109 | 0 to 999 |
| 3 | 1093 | 0 to 9999 |

Reversing the digits returns 3901. Substituting `u8` for the accumulator type fails during expansion at the third digit. Even a call that happens to produce 42 cannot establish that the same function is safe for every valid input.

## Keep the first minimum

An empty prefix has no minimum. The type `Pick?` represents that case without giving up a possible cost or index. A successful result carries both fields. The strict comparison in the update keeps the earlier position on a tie.

```clockwing
type Count = int[0..=4];
type Index = int[0..=3];
struct Pick { at: Index, cost: i8 }

fn cheapest(costs: [i8; 4], count: Count) -> Pick?
    ensures {
        match result {
            none => count == 0,
            some(p) => p.at < count && costs[p.at] == p.cost &&
                all i in 0..count { costs[i] >= p.cost && (i >= p.at || costs[i] > p.cost) },
        }
    }
{
    return fold i in 0..count with best: Pick? = none(Pick) {
        match best {
            none => some(Pick { at: i, cost: costs[i] }),
            some(p) => if costs[i] < p.cost {
                some(Pick { at: i, cost: costs[i] })
            } else {
                best
            },
        }
    };
}

entry cheapest every 1ms deadline 276us fallback none(Pick);
```

The postcondition checks three properties. An empty prefix returns `none`. A present result names a selected position and its actual cost. No selected position has a smaller cost, and every earlier one has a strictly larger cost.

```sh
clockwing test projects/fold/cheapest.cw projects/fold/cheapest.cwt
clockwing eval projects/fold/cheapest.cw 'cheapest([7,-1,-1,-4],3)' 'cheapest([7,-1,-1,-4],4)' 'cheapest([7,-1,-1,-4],0)'
```

The first call returns position 1 and cost −1, the second position 3 and cost −4. The last call returns `none`. The [trace](https://ox24.github.io/clockwing/editor.html?example=cheapest&panel=trace) shows the seed even when no item is selected.

In a copy of the source, replace `costs[i] < p.cost` with `costs[i] <= p.cost`. Now the first call picks position 2. That has the right cost but violates the tie rule. The [saved call](../projects/fold/tie.cwt) passes on the original. Against the modified copy, the check at instruction 122 fails. The [test driver](../tools/test_folds.py) makes this change in a temporary directory, verifies the failure from source and rejects the same counterexample against the original.

## Semantics

1. Evaluate the collection once, or evaluate the lower and exclusive upper endpoints once, in that order. Evaluate the seed exactly once in the surrounding scope. If it faults, the enclosing activation fails even for an empty selection.
2. Visit elements in array order or integers in increasing order. The item and the old accumulator are immutable local names in the body. Neither is visible in the seed. They cannot shadow one another or a live local. The body is a single expression. It can call ordinary functions and construct records, arrays, optional values and enumeration cases.
3. Check each update against the declared type, including field ranges and nominal identity. Retain the inferred range of the actual value for the next update. An out-of-range intermediate value is an error even if a subsequent iteration would overwrite it.
4. A false position mask keeps the previous value. Call obligations apply only where both the enclosing path and the position are active. A selected call that violates a requirement fails the activation. A returned `none` is an ordinary value and later positions still run.

For a range `a..b` the maximum interval runs from the inferred lower bound of `a` to the inferred upper bound of `b`, exclusive. It must contain 1 to 128 possible positions. At run time `a >= b` selects none. Thus `0..count` with `count: int[0..=4]` accepts a zero count, while the literal range `0..0` is a source error under the common iteration rule. The compiler checks arithmetic for every reserved position, even when some values of the endpoints exclude it. A guard does not license unsafe arithmetic.

Use `map` to produce a fixed number of results, `fold` to compute one value, and `for` when the body needs statements, early exit or several independent mutations. See the [grammar](syntax.md#expressions) and [implementation limits](functions.md#limits-of-this-implementation).

## What the proof checks

[Iteration.ordered](../proofs/Iterations.lean) treats an update as a function returning either a value or an error. Applying it over the reserved positions with masks gives the value or first error of an ordinary left fold over just the selected range. There is no assumption of associativity, commutativity or an identity element. This theorem concerns selection and order. The independent language reader [expands the actual expressions](../proofs/FunctionCode.lean) and checks the type of the seed and every update.

The [application proof](../projects/fold/Meaning.lean.inc) starts from the original sources. It proves that division and remainder recover every digit from `decimal` and that `advance` returns its input plus 128. The [binary reviewer](../tools/review.py) checks the selected entry, profile and delivered WebAssembly independently.

```sh
clockwing verify projects/fold/decimal.cw --with projects/fold/advance.cw
clockwing verify projects/fold/cheapest.cw profiles/local.host --emit checked-minimum
python tools/review.py projects/fold/cheapest.cw profiles/local.host checked-minimum/program.wasm --json
```

Choose a fresh output directory for `--emit`. From the extracted native kit, the following commands reproduce the application proofs, independent guest checks and finite comparison.

```sh
python tools/test_folds.py --kit --full
node research/folds.mjs --kit --check
```

## Timing and storage

All three examples use the [illustrative local profile](../profiles/local.host). The bound in microseconds is 10 for release jitter, 10 for setup, 2 per retained instruction and 10 for publication. The bound includes all reserved positions and checks. Each example uses a fixed 1,280-byte workspace and reserves one 64 KiB WebAssembly memory page. A WebAssembly opcode count is a separate measure from the register instruction count.

| Entry | Instructions | Response and deadline | Rejected deadline | Guest bytes | Opcode bounds before / after the gate |
|---|---:|---:|---:|---:|---:|
| `decimal` | 24 | 78 µs | 77 µs | 2,168 | 310 / 49 |
| `cheapest` | 123 | 276 µs | 275 µs | 4,076 | 579 / 55 |
| `advance` | 135 | 300 µs | 299 µs | 9,831 | 2,245 / 49 |

An empty prefix costs the same reserved budget as four items. The example inputs do not establish worst-case execution time on a real processor. A deployment needs justified bounds on the selected runtime, processor, scheduler and I/O path.

The [five comparisons](../research/results/folds.json) produced identical WebAssembly for a fold and its explicit loop in each pair. The two forms together agreed on 27,234 valid calls, 388 failed assertions and 10 late completions. That finite result does not imply that every hand-written loop has the same cost as a fold. The [experiment notes](../research/README.md#ordered-folds) give the input sets and fault schedule.
