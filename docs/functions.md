# Clockwing language guide

Clockwing is a small, statically typed programming language for computations with hard deadlines. Functions operate on values, own a fixed amount of state and return a value. A separate declaration gives an invocation a deadline. An application can use the same code in a library, in a periodic job or in a handler for events with a minimum spacing.

Clockwing has a compiler written in Rust, an independent source reader written in Lean and a fixed-memory WebAssembly target. You write the program in `.cw` files. There is no embedded Rust, C or Lean in the source language. See [the design criteria](models.md) and [the comparison with Rattle](rattle.md).

This guide uses the v0.8 research preview. Run the examples in isolation. The example machine prices are hypothetical. A hard real-time claim about a device needs evidence for the entire path to the specified endpoint.

## Start a project

With the CLI on your path, run `clockwing new demo` from a directory where `demo` does not exist. The command creates a new local project. No dependency download or external build system is needed to run it. You can also [open the same project in the browser](https://ox24.github.io/clockwing/editor.html?example=start&panel=tests).

```sh
cd demo
clockwing check main.cw
clockwing test main.cw main.cwt
clockwing trace main.cw 'distance(-5, 3)'
clockwing contract main.cw --call 'distance(-5, 3)' --candidate 9
clockwing check app.cwp example.host
clockwing simulate app.cwp example.host calls.cwr
```

The first four commands after `cd` operate on the function alone. The manifest `app.cwp` places `entry.cw` after the function. Its deadline applies to one call. The last two commands read the hypothetical host costs. See the [starter README](../projects/start/README.md) for experiments with a weaker specification and a tighter deadline.

The editor reads the source, manifest, tests, calls and profile from the same files as the CLI. Select them together with **Open files** for a local project. To keep your edits choose **Save project**. A downloaded project uses `units/program.cwp`, `cases.cwt`, `run.cwr` and `profile.host`. Follow its README when working from that archive.

## Write a function

Open [maximum.cw](../programs/maximum.cw). Every value in `xs` lies between −32,768 and 32,767. The result has the same type.

```clockwing
fn maximum(xs: [i16; 4]) -> i16
    ensures { all x in xs { x <= result } }
    ensures { any x in xs { x == result } }
{
    var best = xs[0];
    for x in xs {
        if x > best { best = x; }
    }
    return best;
}

entry maximum deadline 120us fallback 0;
```

The first property requires an upper bound. An implementation that always returned 32,767 could satisfy it. The second requires the bound to occur in the array. Together the two properties specify the maximum, even for four equal elements. Each predicate applies to the whole array.

Call the function with two different buffers. The second tests a common error in reductions, initializing the best value to zero.

```sh
clockwing eval programs/maximum.cw 'maximum([8, -3, 5, 2])' 'maximum([-8, -3, -5, -2])'
clockwing test programs/maximum.cw programs/maximum.cwt
clockwing check programs/maximum.cw
```

The calls return `8` and `-2`. The test file also covers repeated values and the integer endpoints. Try replacing `xs[0]` with `0` in a copy. Type checking still succeeds. The test on the negative buffer and the second postcondition both catch the defect.

## Reuse a function across buffer sizes

[Open the buffer example](https://ox24.github.io/clockwing/editor.html?example=center&panel=functions). A function can take a size parameter. In [center.cw](../programs/center.cw) the same two functions handle buffers of one, two, three or four integers. Each declared size has a concrete signature. A call such as `center[3]([2, -7, 0])` returns `[3, -6, 1]`.

```clockwing
// The same two functions accept four buffer lengths.
type Residual = int[-65535..=65535];

fn mean[N in 1..=4](xs: [i16; N]) -> i16
    ensures { result == (sum x in xs { x }) / N }
{
    var total = 0;
    for x in xs { total += x; }
    return total / N;
}

fn center[N in 1..=4](xs: [i16; N]) -> [Residual; N]
    ensures { all i in 0..N { result[i] - result[0] == xs[i] - xs[0] } }
    ensures { sum x in result { x } == (sum x in xs { x }) % N }
{
    let bias = mean[N](xs);
    return map x in xs { x - bias };
}

entry center[4] every 1ms deadline 200us fallback [0; 4];
```

Here `N` is fixed while the function is compiled. `mean[N]` takes exactly that many samples. For the three-element call, the total is −5 and integer division truncates toward zero, giving a mean of −1. Subtracting the same bias preserves each difference with the first sample. The outputs sum to −2, the signed remainder of −5 divided by three. Requiring a zero sum would rule out valid results. Both properties together specify the whole output vector. The [external proof](../programs/Center.lean.inc) derives this result for any positive length and checks the implementation at all four declared sizes.

The entry binds only `center[4]` to the 1 ms release and 200 µs deadline. Under [the example host](../profiles/local.host) its 57 operations give a 144 µs response bound. The three-element version has 46 operations. It needs its own entry and timing check before deployment. An input-dependent number of live elements within one fixed buffer is a different case. See [variable-length work](#variable-length-work).

```sh
clockwing inspect programs/center.cw
clockwing eval programs/center.cw 'center[3]([2,-7,0])'
clockwing test programs/center.cw programs/center.cwt
clockwing explore programs/center.cw 'mean[1]'
clockwing verify programs/center.cw
clockwing contract programs/center.cw --require-unique
clockwing verify programs/center.cw profiles/local.host
```

**Inspect a function.** The CLI and the editor's **Check code** action list the concrete signatures, original source positions, contract counts, operation counts, private cells and bytes in each argument and result image. The editor can jump to a definition, explore its finite domain or append a call without deleting your earlier calls. Templates type-check. A precondition may still refuse the chosen arguments. Counts describe a standalone call, including functions it calls. Adding the rows would count some work twice.

**Choose the proof scope.** The library command `verify FILE` checks eight definitions here. The [coverage theorem](../proofs/Families.lean) connects a successful proof to every size of each family. An unused size with an unsatisfied contract prevents library verification. `contract FILE --require-unique` checks that the specified entry has at most one permitted result per admissible context. `verify FILE HOST` checks the deployed entry, including its expanded calls, against a host and actual guest. It supplies no deployment guarantee for another size.

**Choose the size before execution.** Use a positive integer or a static expression involving earlier constants or the enclosing size parameter. Each function can declare one inclusive range of up to 32 sizes between 1 and 128. Parameters may appear in types, constant positions, contracts and the body. An earlier family can be called at a fixed size or the enclosing size. Forward calls, recursion, omitted sizes and runtime size arguments are rejected. A size adds no argument to the executable. The ordinary storage and expansion bounds still apply to every member checked.

During functional evaluation, `previous[1]` and `previous[2]` own separate histories. `previous[02]` and `previous[2]` refer to the same member. A [child step](#state-and-composition) owns a history per instance, even when two steps call the same size.

## Share calculations across calls

Use `shared fn` to make repeated calculations eligible for register reuse. A shared function may call earlier pure functions, use local variables and declare contracts. It cannot own persistent cells or step a stateful instance. Within a module the public spelling is `export shared fn`. Keep an ordinary `fn` when each occurrence should have a separate expansion.

```clockwing
shared fn power(i: i8, q: i8) -> int[0..=32768] {
    let p = i * i + q * q;
    assert p >= 0;
    return p;
}

fn windows(xs: [i8; 15], ys: [i8; 15]) -> [int[0..=262144]; 8] {
    return map k in 0..8 { sum j in k..(k + 8) { power(xs[j], ys[j]) } };
}

entry windows every 1ms deadline 526us fallback [0; 8];
```

This function builds eight overlapping windows of eight samples each. The power of a particular sample depends on the same pair of inputs whenever it appears. The first request emits the calculation. Each later use can read that result, but it still performs its own assertion. There are 542 requests and 248 retained instructions. Under `profiles/local.host` the bound is exactly 526 µs. Removing `shared` exceeds the instruction limit.

Run `clockwing ir projects/pulse/windows.cw --slots` to inspect the assignments. `clockwing verify projects/pulse/windows.cw` checks the assignments and proves the result equivalent to the full computation. The [sharing guide](sharing.md) details the conditions, original failure locations and proof scope.

## Build an array with `map`

[Trace a matrix transpose](https://ox24.github.io/clockwing/editor.html?example=transpose&panel=trace) in the editor. The first call visits four columns. Within a column it reads four rows in order. Each `map` returns one value per input position, so nesting the two expressions builds another square matrix.

```clockwing
// Row-major input and output. The column index becomes a row index.
fn transpose[N in 1..=4](rows: [[i8; N]; N]) -> [[i8; N]; N] budget 4 * N * N ops
    ensures { all i in 0..N { all j in 0..N { result[j][i] == rows[i][j] } } }
{
    return map column in 0..N { map row in rows { row[column] } };
}

fn twice[N in 1..=4](rows: [[i8; N]; N]) -> [[i8; N]; N]
    ensures { result == rows }
{
    return transpose[N](transpose[N](rows));
}

entry transpose[4] every 1ms deadline 158us fallback [[0; 4]; 4];
```

```sh
clockwing eval programs/transpose.cw 'transpose[2]([[1, 2], [3, 4]])'
clockwing trace programs/transpose.cw 'transpose[2]([[1, 2], [3, 4]])'
clockwing test programs/transpose.cw programs/transpose.cwt
clockwing verify programs/transpose.cw
clockwing verify programs/transpose.cw profiles/local.host
```

The first call returns `[[1, 3], [2, 4]]`. In the trace, `[0] = 1` and `[1] = 3` are the first two element results. The outer expression then records `[0] = [1, 3]`. Use an ordinary function call to try any declared size. Timed replay uses the declared entry, `transpose[4]`.

At size four the entry uses 64 operations. With the example host, 10 µs jitter, 10 µs fixed work, 64 × 2 µs and 10 µs handoff give **158 µs**. A 158 µs deadline is admitted at equality. Change the deadline to 157 µs and the timing check must refuse it. The separate function `twice[4]` expands to 128 operations. It has no deadline until a deployment selects it. These figures assume the example prices.

### When to use a loop

Use `map` when the result has one element for each position. The expression can read outer bindings and call pure helpers. Its binder is local and immutable. Each result can be a record, a nested array or an error value. A call to an ordinary function named `map` still parses as a call.

```clockwing
fn ratios(xs: [i32; 3], scale: i32) -> [i32?; 3] {
    return map x in xs { checked_div(x, scale) };
}
```

The call `ratios([-2147483648, 1, 0], -1)` returns `[none, some(-1), some(0)]`. The invalid division is an ordinary absent value. An unhandled assertion failure in a selected element faults the whole invocation. No partial array is committed.

Use `for` for a changing prefix, a recurrence or an early exit. If `n: int[0..=4]` then `map i in 0..n { i }` is rejected because the number of results could change. A fixed-capacity array, a count and `for i in 0..n` express that case. See [running totals](../programs/prefix.cw). For a single answer, use `sum`, `any` or `all` where applicable.

## Reduce a sequence with a typed accumulator

```clockwing
type Digit = int[0..=9];

fn decimal(digits: [Digit; 4]) -> int[0..=9999]
    ensures { result == digits[0] * 1000 + digits[1] * 100 + digits[2] * 10 + digits[3] }
{
    return fold d in digits with value: int[0..=9999] = 0 { 10 * value + d };
}

entry decimal sporadic 500us deadline 78us fallback 0;
```

The body sees the next digit and the value produced by the preceding step. The first step sees 0. A left fold makes the order explicit. The compiler checks the range at every update. A tighter type such as `u8` would reject this program because three digits can represent 999.

An accumulator can hold a record, an array, an enumeration or an optional value. For a prefix of variable length, `fold i in 0..count with best: Pick? = none(Pick) { ... }` starts with no selection and returns that seed when `count` is zero. It still reserves work for the maximum count. Use a loop for statements and early returns.

[Trace a decimal conversion](https://ox24.github.io/clockwing/editor.html?example=decimal&panel=trace) · [Check a first minimum and its deadline](folds.md)

## Compare an algorithm with a stronger specification

[Inspect edit distance](https://ox24.github.io/clockwing/editor.html?example=edit&panel=contract). This function finds the fewest insertions, deletions and substitutions needed to transform one three-byte word into another. Match costs zero. Every edit costs one.

```clockwing
// Compare two sequences of three symbols using a single dynamic programming row.
type Word = [u8; 3];

fn edit(a: Word, b: Word) -> int[0..=3]
    ensures { (result == 0) == (a == b) }
    ensures { result <= sum k in 0..3 { if a[k] == b[k] { 0 } else { 1 } } }
{
    var distance = map k in 0..4 { k };
    for i in 0..3 {
        var northwest = distance[0];
        distance[0] = i + 1;
        for j in 0..3 {
            let cost = if a[i] == b[j] { 0 } else { 1 };
            let north = distance[j + 1];
            let west = distance[j];
            distance[j + 1] = min(northwest + cost, 1 + min(north, west));
            northwest = north;
        }
    }
    return distance[3];
}

entry edit deadline 250us fallback 3;
```

The map initializes the costs of matching the empty word with prefixes of the second word. The nested loops update that row in place. `northwest` saves a value the inner loop would otherwise overwrite.

```sh
clockwing eval programs/edit.cw 'edit([1, 2, 3], [2, 3, 1])'
clockwing contract programs/edit.cw --case '1,2,3,2,3,1'
clockwing test programs/edit.cw programs/edit.cwt
clockwing verify programs/edit.cw
clockwing check programs/edit.cw profiles/local.host
```

The actual answer is **2**. Remove the first byte and append it at the end. A single substitution cannot correct three positions, and an insertion or deletion alone changes the length.

The first clause excludes zero. The second permits any positive answer up to three. So `1` and `3` remain permitted even when `verify` succeeds. The [external specification](specifications.md) states that an alignment with the reported price exists and that every possible alignment costs at least that much. Run `python tools/programs.py --proof` in a built checkout or add `--kit` in a trusted native archive to check the proof and its deliberately wrong counterpart.

The deployed function declares one call with a 250 µs deadline. Its 93 operations give a 216 µs bound on the same hypothetical host. A correct answer and a timely handoff require separate evidence.

## Calculate types and budgets

[Run the buffer parser](https://ox24.github.io/clockwing/editor.html?example=segments&panel=functions). A list of `N` item lengths describes `N + 1` boundaries, including the end of the last item. [segments.cw](../programs/segments.cw) uses this relationship in the return type of `offsets` and in the argument type of `segment`. A caller cannot ask for item 4 in a four-item buffer. The amount of data available is only known at run time, so `segment` returns an optional span.

```clockwing
// Locate one span in a buffer described by item lengths.
const ITEMS = 4;
const LIMIT = ITEMS * 255;
type Position = int[0..=LIMIT];
struct Span { start: Position, stop: Position }

fn offsets[N in 1..=ITEMS](sizes: [u8; N]) -> [int[0..=255 * N]; N + 1] budget 4 + 6 * N ops
    ensures { result[0] == 0 }
    ensures { all i in 0..N { result[i + 1] - result[i] == sizes[i] } }
{
    var out = [0; N + 1];
    for i in 0..N {
        out[i + 1] = out[i] + sizes[i];
    }
    return out;
}

fn segment[N in 1..=ITEMS](sizes: [u8; N], index: int[0..=N - 1], available: Position) -> Span?
    ensures {
        match result {
            none => sum x in sizes { x } > available,
            some(s) => sum x in sizes { x } <= available &&
                s.start == sum i in 0..N { if i < index { sizes[i] } else { 0 } } &&
                s.stop == s.start + sizes[index] && s.stop <= available,
        }
    }
{
    let bounds = offsets[N](sizes);
    if bounds[N] > available { return none(Span); }
    return some(Span { start: bounds[index], stop: bounds[index + 1] });
}

entry segment[ITEMS] sporadic 2ms deadline 300us fallback none(Span);
```

```sh
clockwing inspect programs/segments.cw
clockwing eval programs/segments.cw 'segment[4]([200,8,7,9],1,224)'
clockwing eval programs/segments.cw 'segment[4]([200,8,7,9],1,223)'
clockwing eval programs/segments.cw 'segment[4]([2,0,5,1],1,8)'
clockwing test programs/segments.cw programs/segments.cwt
clockwing verify programs/segments.cw
clockwing contract programs/segments.cw --require-unique
clockwing check programs/segments.cw profiles/local.host
```

The first call returns `some(Span { start: 200, stop: 208 })`. The second returns `none`. Although the requested item is present, one byte is missing from the complete buffer. The third returns `some(Span { start: 2, stop: 2 })`. This item is empty and the buffer is valid. The contract specifies all three outcomes.

The standalone operation counts for `offsets` are 10, 16, 22 and 28. Each meets its budget of `4 + 6 * N` exactly. That budget applies to one function. The deadline covers the complete entry and its host costs. Under the example profile, `segment[4]` uses 106 operations and has a 242 µs response bound. Setting the deadline to `242us` passes. Setting it to `241us` fails.

**Static arithmetic.** Array lengths, integer bounds, loop limits, size arguments, durations and budgets can use `+`, `-`, `*`, `/`, `%`, parentheses, earlier integer constants and `len` of an earlier array constant. A function sees the declarations preceding its definition, even when called from later in the file. The compiler evaluates these expressions before emitting any instructions. There is no call to user code at this stage. In executable code, `len(xs)` also accepts a parameter of fixed array type.

The [arithmetic proof](../proofs/Constants.lean) checks every intermediate result. A constant such as `2147483647 + 1 - 1` fails at the addition. Division truncates toward zero and any zero divisor is an error. See the [grammar](syntax.md#declarations) for the distinction between an unsigned count and a signed expression.

## Format a source file

Use **Format** in the [editor](https://ox24.github.io/clockwing/editor.html) or **Format tests** in the Tests panel. Alt + Shift + F acts on the focused editor. Undo the layout with the same button or Ctrl/⌘ + Z before editing again. Each source file in a project can be formatted separately.

```sh
clockwing fmt programs/maximum.cw
clockwing fmt programs/maximum.cw --check
clockwing fmt programs/search.cwt --out formatted.cwt
```

The first command prints a preview. The second exits unsuccessfully if the file differs from that layout. The third creates a new file and refuses to replace an existing one. The formatter uses four spaces, line feeds and a target width of 96 columns. It accepts a single structured `.cw` unit or `.cwt` suite, including a unit whose types are defined elsewhere. It checks balanced delimiters and uses the compiler lexer to confirm that the token sequence, comment text and attachment to surrounding tokens survived. Trailing horizontal whitespace is removed. Formatting does not validate names or types.

A source-bound proof identifies the exact bytes you checked. After reformatting, rerun verification even if the executable is unchanged.

## Read a compiler diagnostic

If the denominator of an integer division can be zero, the compiler points to the operator. This is the diagnostic for a division on the third line of `scale.cw`.

```text
scale.cw:3:9: error: scale · divisor may be zero — use checked_div for a result that may be absent
3 |         / by;
  |         ^
```

If an absent value is a normal outcome, return `checked_div(x, by)` as `i32?` and handle it with a `match`. If the interface requires positive divisors, give the argument a type such as `int[1..=32767]`. Changing the argument type changes which calls are legal. Make that choice based on the specification.

The location uses the original filename, a one-based row and a one-based byte column. Source tokens are ASCII. With a `.cwp` project, open the indicated source unit. The compiler points to the actual expectation in a `.cwt` suite, to a bad row in a simulation script, or to the relevant host field where available. Line-only errors underline the first token of that line. A command-line argument is identified by its call number.

In the [web editor](https://ox24.github.io/clockwing/editor.html) select **Show line** to focus the target. For VS Code, the [problem matcher and two tasks](../editors/vscode/README.md#compiler-diagnostics) send the same locations to the Problems panel.

## Decide what to verify

Use the CLI from a trusted source. The proof commands use Z3 and Lean on the path. For a first run with only the compiler, use `eval`, `test` and `check`. Run the following in a checkout or extracted kit with a new destination directory.

```sh
clockwing verify programs/maximum.cw
clockwing contract programs/maximum.cw --verify
clockwing check programs/maximum.cw profiles/local.host
clockwing verify programs/maximum.cw profiles/local.host --emit maximum-build
python tools/review.py programs/maximum.cw profiles/local.host maximum-build/program.wasm
```

| Operation | Question answered |
| --- | --- |
| `eval FILE CALL…` | What do these ordinary function calls return, starting with fresh state? |
| `trace FILE CALL…` | Which statements run and which changes commit or reset on each call? |
| `test FILE TESTS` | Do the calls in each test group produce the specified values and refusals? |
| `inspect FILE` | Which functions and sizes can I call, where are they defined, and how much storage and work do they require? |
| `check FILE` | Does every definition have valid types, bounded control flow and storage? |
| `explore FILE [FUNCTION]` | Does a complete enumeration of the declared inputs and previous states find a failed assertion or contract? |
| `explore FILE [FUNCTION] --save-case NEW.cwt` | Can the failed instruction be reached by ordinary calls from the initial state? |
| `refute FILE CASE.cwt` | Can Lean confirm that this particular history violates the source contract? |
| `verify FILE` | Can Lean establish the claims for every definition, including helpers unused by an entry? |
| `contract FILE --verify` | For the selected entry, can two different return values satisfy the written obligations under the same conditions? |
| `check FILE HOST` | Does the entry meet its static resource and time bounds using the given costs? |
| `verify FILE HOST` | Does the exact guest built from the entry meet the functional and timing obligations in the model? |
| [`tools/review_library.py`](verification.md#review-every-function-from-source) | Can a reviewer prove the obligations for the whole library directly from source, without installing Clockwing or Z3? |
| `tools/review.py` | Can the fixed Lean checker reconstruct the entry from the supplied source and host and accept these exact WebAssembly bytes? |

An entry proof covers its expansion. Use the library check too when you intend to reuse helpers outside that expansion. `--emit` saves the source, profile, WebAssembly, proposed proof and checked report. The independent reviewer consumes the three data files. Run it from a trusted checkout. Never execute Lean text received from an untrusted build. For a nontrivial initial precondition, supply an admissible first example as described in [independent review](origin.md).

`contract` checks the freedom left by the specification. It can prove that **more than one result is permitted** and return success because that is the fact it established. Use `--require-unique` in a gate that must reject ambiguity. Add `--state` when the next state must also be fixed. By default the comparison uses Clockwing equality. An absent option has no visible payload. Only the chosen enum case contributes its data. Add `--packed` to compare all stored scalars, including unused payloads. See [contract semantics](contracts.md).

## Find a failed obligation

The [variable-length encoder](../programs/varint.cw) encodes all 65,536 unsigned 16-bit integers. Run `clockwing explore programs/varint.cw`. Now change `limit 2` to `limit 1` in a copy. The first failing argument is 16,384. Both versions use bounded control flow, but only the original establishes that the loop is finished.

```text
counterexample · encode · line 16 · loop still active after 1 iteration · slot 19
  while n >= 128 limit 1 {
Reproduce from initialization with encode(16384)
```

On a failed symbolic check Z3 may choose a different example. Clockwing replays the solver's observations in its integer evaluator and checks the suggested call from initialization. A failure from another prior state includes that state's values. Some states inside declared ranges may never be reachable. For an entry, `clockwing prove FILE` separately explores the reachable graph from the declared seed.

`explore` checks the selected entry or the only function in a library. Supply a function name to select a helper. It checks at most 500,000 argument and prior-state combinations. An incomplete search is inconclusive. An empty initial precondition domain is an error. Neither a test nor a successful search discharges the target timing assumptions.

### Save a regression

Use `clockwing explore projects/window/broken.cw --save-case failed.cwt`. This command should fail. It also writes an [executable test](../projects/window/sequence.cwt) to a **new** file. The old state that causes the violation takes two successful calls to reach. In the [editor exercise](https://ox24.github.io/clockwing/editor.html?example=window), choose **Explore inputs** and **Add to tests**. Each `accept` call requires success, so the third one fails on the original code.

```sh
clockwing test projects/window/broken.cw failed.cwt
clockwing refute projects/window/broken.cw failed.cwt
clockwing test projects/window/fixed.cw failed.cwt
clockwing verify projects/window/fixed.cw
```

Run these separately. `test` on the broken source fails. `refute` succeeds when Lean establishes the failure. Both checks on the repair should pass. Preserve value tests alongside the regression. A change to a requirement can make `accept` succeed without repairing a returned value. Follow the [full exercise](../projects/window) to see a change that passes a proof but loses a sample.

`verify FILE [HOST] --save-case NEW.cwt` can save a symbolic counterexample in the same format. The [replay check](verification.md#check-a-counterexample) must reproduce the prior state and failed instruction. An unreachable state, a search limit, a timing rejection or a timeout produces no test.

## Data and control flow

A file contains definitions in dependency order. Use `//` for a line comment. Newlines and indentation carry no meaning. Names start with an ASCII letter and contain letters, digits and underscores. They are case sensitive. Each function has typed parameters, one explicit return type and a return on every path. A record can carry several results. Constants, record types, enumerations and helpers must be declared before use.

```clockwing
type Lane = int[0..=3];
struct Frame { samples: [i16; 4], enabled: bool }

fn read(frame: Frame, lane: Lane) -> i16? {
    if !frame.enabled { return none(i16); }
    return some(frame.samples[lane]);
}

fn scaled(frame: Frame, lane: Lane, divisor: i32) -> i32? {
    return match read(frame, lane) {
        some(x) => checked_div(x, divisor),
        none => none(i32),
    };
}
```

This is a complete library. Use `clockwing eval path.cw 'scaled(Frame { samples: [8, 2, 4, 6], enabled: true }, 0, 2)'` to obtain `some(4)`. A zero divisor returns `none`. Both outcomes are normal return values. An invalid lane is outside the argument type and cannot enter through a source call.

| Kind | Forms and rules |
| --- | --- |
| Truth | `bool` with `true` and `false`. There is no implicit integer-to-Boolean conversion. |
| Integer | `u8`, `u16`, `i8`, `i16`, `i32`, or an inclusive interval such as `int[-30..=50]`. An expression fits a destination when its inferred interval is contained in the declared one. |
| Array | `[T; N]` with fixed nonzero length. Initialize with `[1, 2, 3]` or `[0; N]`. Access with `xs[i]` when i is statically in bounds, or `get(xs, i)` for a fallible lookup. |
| Record | `struct Point { x: i16, y: i16 }`. Construct with `Point { x: 2, y: 7 }` or field shorthand `Point { x, y }`. Read `p.x`. The field order in the declaration determines the layout. |
| Enumeration | `enum Mode { Ready, Waiting }`. Compare `Mode.Ready` with members of the same declaration. A `match` must cover each variant exactly once. Numeric casts are unavailable. |
| Case with data | `enum Message { Data(u16), Empty }`. Construct `Message.Data(9)` and read its value in a `Message.Data(n)` arm. |
| Option | `T?` with `some(value)` and `none(T)`. Inspect with `match`. The payload is visible only in the `some` arm. `some(0)` and `none(i32)` differ. |
| Alias | `type Samples = [i16; 4];` gives an existing type another spelling. Record and enumeration declarations introduce distinct types. |

A plain `let` is immutable. Use `var` for a local value that changes. Explicit types limit all assignments. Without an annotation the checker follows the value range as it changes, including at a branch join. You can update a whole value, field, array element or nested path. No alias to the previous contents survives through a pointer. Plain arguments are values.

Expressions use ordinary precedence, from field and index selection through unary `!` and `-`, multiplicative `* / %`, additive `+ -`, comparisons, equality, `&&` and `||`. Parenthesize mixtures of logical conditions for clarity. Arithmetic uses signed 32-bit intermediates. Division truncates toward zero. The remainder has the dividend's sign or is zero. `-2147483648 % -1` gives zero. `-2147483648 / -1` overflows. A direct operator requires safe intermediate bounds. For a varying divisor the conservative remainder calculation may reject a safe mathematical expression. Use a constant divisor or narrower ranges when appropriate.

Use `==` and `!=` on whole records or arrays as well as scalars. Both sides must have compatible types. Two absent options compare equal regardless of their unused storage. An absent value differs from every present one, including `some(0)`. Every component contributes to the work bound.

The built-ins are `min`, `max`, `abs`, `clamp(x, lo, hi)`, `len`, `get`, `checked_div`, `some` and `none`. `checked_div(a, b)` returns an absent result for either zero division or signed overflow. See [the complete quotient proof](../programs/Channel.lean.inc). `abs` needs a range that excludes the most negative signed 32-bit integer.

### Bounded algorithms

- `if` supports an optional `else` in a statement. As an expression it requires both values. A `return` anywhere in the function, including inside nested loops, ends that call.
- `for x in xs` visits the elements of the original array value in order. `for i in from..to` evaluates both endpoints once, then visits increasing integers from `from` up to but excluding `to`. Both endpoints may depend on the input. If `to <= from` the loop does nothing.
- `while condition limit N` lets data determine which iterations are active. If control reaches the next test after N iterations, the condition must be false. A true condition violates an assertion. A `break` or `return` leaves the loop without another test.
- `continue;` skips to the next iteration. `break;` leaves the innermost loop. Code after an unconditional transfer in the same block is rejected. Include a return for the case where the loop finishes normally.
- [`map x in xs { expression }`](#build-an-array-with-map) constructs an array in order. A fixed signed integer range can replace `xs`. Every element must be present.
- `all x in xs { predicate }` and `any x in xs { predicate }` are finite conjunction and disjunction. `sum i in 0..N { expression }` adds integers in order. All three forms work over arrays or bounded ranges. The bound name is local. On an empty range the results are `true`, `false` and `0` respectively. All selected elements are checked, including the last one. Every partial sum must fit.
- `&&` and `||` guard the right operand's call obligations. The compiler builds total expressions on both paths and charges both. A test like `i >= 0 && i < len(xs)` can refine the range of a named integer. Use `get` if the checker cannot establish a direct index. A predicate such as `y != 0` can leave two disjoint signed intervals, so `checked_div` is useful.

### Selecting a case

A `match` can compute a value or choose a block of statements. [Resource ownership](../programs/slots.cw) uses both. The caller can reserve a free slot, release a slot it owns or inspect the current owner. The contract asks three separate questions. Did the caller receive the new owner? Did every other slot stay unchanged? Did the operation respect the previous owner?

```clockwing
// Reserve an unused slot. Only its owner may release it.
enum Request { Reserve, Release, Inspect }
type Slot = int[0..=1];

fn access(op: Request, slot: Slot, user: u8) -> u8?
    ensures { result == after(owners)[slot] }
    ensures { all i in 0..len(owners) { i == slot || after(owners)[i] == owners[i] } }
    ensures {
        result == match op {
            Request.Reserve => if owners[slot] == none(u8) { some(user) } else { owners[slot] },
            Request.Release => if owners[slot] == some(user) { none(u8) } else { owners[slot] },
            Request.Inspect => owners[slot],
        }
    }
{
    state owners: [u8?; 2] = [none(u8); 2];

    let old = owners[slot];
    match op {
        Request.Reserve => {
            if old == none(u8) {
                owners[slot] = some(user);
            }
        },
        Request.Release => {
            match old {
                some(id) => {
                    if id == user {
                        owners[slot] = none(u8);
                    }
                },
                none => { return none(u8); },
            }
        },
        Request.Inspect => { return old; },
    }
    return owners[slot];
}

entry access sporadic 2ms deadline 500us fallback none(u8);
```

[Trace the example](https://ox24.github.io/clockwing/editor.html?example=slots&panel=trace) or run these calls together.

```sh
clockwing eval programs/slots.cw 'access(Request.Reserve,0,0)' 'access(Request.Release,0,12)' 'access(Request.Release,0,0)'
clockwing test programs/slots.cw programs/slots.cwt
clockwing simulate programs/slots.cw profiles/local.host programs/slots.cwr
clockwing verify programs/slots.cw
```

The replies are `some(0)`, `some(0)` and `none`. An unsuccessful release is a normal result. The request keeps the existing owner. The two slots have separate values, and an invocation commits their updates together. The [seven-call simulation](../programs/slots.cwr) reserves both slots. It deliberately injects gate times outside the modeled work bound, with 10 µs reserved for publication. The fourth call hands off at exactly 500 µs. The fifth would hand off at 501 µs, so the guest returns `Late` with the fallback and resets both. The last two calls see empty slots. This tests the response to a violated assumption. A late check cannot recover time already lost.

The subject is evaluated once. Each arm starts from the same incoming values. A block can declare locals, update writable bindings, return from the function or use `break` and `continue` inside a loop. The name `id` exists only in the `some` arm. An empty arm uses `{}`. One comma separates successive arms. A statement needs no semicolon after the closing brace. Missing cases, repeated labels and branches belonging to a different enum are errors.

[Decision.selection](../proofs/Decisions.lean) proves that a successfully read list of enum cases selects exactly the arm for a legal tag, for any order and any set of arm results. It treats those results as parameters. Checking the actual code in the arms is a separate obligation of `verify`. The register program pays for the alternatives even when a particular source call exits early.

### Return a reason for refusal

A caller that requests three units from an account holding one needs to know how many are missing. A Boolean cannot supply the amount. The type `Reply` makes it possible to give a precise reason and handle it without exceptions. The caller must handle every case in a `match`.

[Try the contract in the editor](https://ox24.github.io/clockwing/editor.html?example=credit&panel=contract) or open [credit.cw](../programs/credit.cw). The helper `accounts` specifies the signed balance equation. The function `transfer` implements it by handling the two directions separately.

```clockwing
// Transfer a bounded quantity. A refusal retains the previous credit.
type Credit = int[0..=3];
type Amount = int[1..=3];
enum Request { Take(Amount), Give(Amount), Read }
enum Reply { Balance(Credit), Need(Amount), Full, Unavailable }

fn change(request: Request) -> int[-3..=3] {
    return match request {
        Request.Take(n) => -n,
        Request.Give(n) => n,
        Request.Read => 0,
    };
}

// Specify the transition in terms of a signed change.
fn accounts(old: Credit, delta: int[-3..=3], reply: Reply, current: Credit) -> bool {
    let target = old + delta;
    return match reply {
        Reply.Balance(n) => n == target && current == n,
        Reply.Need(missing) => target == -missing && current == old,
        Reply.Full => target > 3 && current == old,
        Reply.Unavailable => false,
    };
}

fn transfer(request: Request) -> Reply
    ensures { accounts(credit, change(request), result, after(credit)) }
{
    state credit: Credit = 1;

    match request {
        Request.Take(n) => {
            let left = credit - n;
            if left < 0 { return Reply.Need(-left); }
            credit = left;
        },
        Request.Give(n) => {
            let total = credit + n;
            if total > 3 { return Reply.Full; }
            credit = total;
        },
        Request.Read => {},
    }
    return Reply.Balance(credit);
}

entry transfer sporadic 2ms deadline 500us fallback Reply.Unavailable;
```

`Request.Take(n)` binds the amount for just that arm. `Request.Read` needs no amount. In an expression the arm provides a value. In a statement the arm can update a local or the private balance and return early. A constructor takes at most one value. Use a record as the value if a case needs several fields. There is no implicit conversion between similar declarations.

```sh
clockwing test programs/credit.cw programs/credit.cwt
clockwing eval programs/credit.cw 'transfer(Request.Take(3))' 'transfer(Request.Read)'
clockwing contract programs/credit.cw --call 'transfer(Request.Take(3))' --candidate 'Reply.Need(1)'
clockwing contract programs/credit.cw --state --finite
clockwing contract programs/credit.cw --state --require-unique
clockwing verify programs/credit.cw profiles/local.host
clockwing simulate programs/credit.cw profiles/local.host programs/credit.cwr
```

The first call returns `Reply.Need(2)` and the second returns `Reply.Balance(1)`. A refusal is a successful call and preserves the balance. `Reply.Need(1)` would give the wrong amount. The contract excludes it. In a copy, replace `target == -missing` with `target < 0`. The same 16 checks pass, yet `--candidate` now admits the wrong amount. Try `--require-unique` on the edited version. It reports an alternative and exits with failure. The [contract guide](contracts.md#cases-with-data) explains the difference between a unique reply and a unique representation.

The [script](../programs/credit.cwr) also shows a runtime failure. The example profile budgets 10 µs for commit. A gate at 490 µs allows publication at the 500 µs deadline. A gate at 491 µs makes the call late. The runtime returns `Reply.Unavailable` and resets the balance to 1. The script deliberately exceeds the assumed execution time. Under the declared assumptions the admission bound is 210 µs for all paths, including recovery. Tightening the deadline to 210 µs passes, and 209 µs fails. A real deployment must establish the bounds independently.

### Variable-length work

[Running totals](../programs/prefix.cw) processes a buffer that may be only partly filled. The caller supplies the number of valid positions. The first clause describes every prefix sum. The second requires every unused element of the result to be zero.

```clockwing
// Running totals for a variable number of signed increments.
type Count = int[0..=4];
type Increments = [i16; 4];
type Totals = [i32; 4];

fn prefix(xs: Increments, count: Count) -> Totals
    ensures { all i in 0..count { result[i] == sum j in 0..i + 1 { xs[j] } } }
    ensures { all i in count..len(xs) { result[i] == 0 } }
{
    var total = 0;
    var out = [0; 4];
    for i in 0..count {
        total += xs[i];
        out[i] = total;
    }
    return out;
}

entry prefix deadline 200us fallback [0; 4];
```

```sh
clockwing eval programs/prefix.cw 'prefix([3,-2,7,9],3)' 'prefix([3,-2,7,9],0)'
clockwing trace programs/prefix.cw 'prefix([3,-2,7,9],3)'
clockwing verify programs/prefix.cw
clockwing check programs/prefix.cw profiles/local.host
```

The first call returns `[3, 1, 8, 0]`. The second returns four zeros. Try changing the count to `4`. The last total becomes `17`. Changing it to `5` fails at the call boundary. The type `Count` allows any number of valid positions from zero to four.

The compiler reserves positions from the lowest possible start to the highest possible stop, excluding that stop. It rejects a span below 1 or above 128. For example, `start..stop` with both endpoints in `int[-2..=2]` reserves positions −2, −1, 0 and 1. Calling with `1..-1` visits none. Changing a variable inside a loop cannot move either endpoint.

A [Lean proof](../proofs/Iterations.lean) checks that the active positions match the source range in order. Even a call with no data pays for the worst case in the timing model. For `prefix` the register program has 67 instructions and the example host gives a bound of 164 µs for every count. [Try the calls in the editor](https://ox24.github.io/clockwing/editor.html?example=prefix&panel=trace).

### Early exits

[First match](../programs/search.cw) shows how the loop and the specification can describe the same computation in different ways. The loop stops at the first match. The contract rules out an earlier match and requires proof of absence before returning `none`.

```clockwing
type Code = int[0..=7];
type Index = int[0..=3];

fn find(xs: [Code; 4], key: Code) -> Index?
    ensures {
        match result {
            some(i) => xs[i] == key && all j in 0..4 { j >= i || xs[j] != key },
            none => all x in xs { x != key },
        }
    }
{
    for i in 0..len(xs) {
        if xs[i] == key { return some(i); }
    }
    return none(Index);
}

entry find deadline 250us fallback none(Index);
```

```sh
clockwing eval programs/search.cw 'find([5, 1, 2, 1], 1)' 'find([5, 1, 2, 1], 7)'
clockwing explore programs/search.cw
clockwing ir programs/search.cw
clockwing check programs/search.cw profiles/local.host
```

These calls return `some(1)` and `none`. There are 8⁵ = 32,768 possible inputs. An early exit suppresses later changes and obligations on that path. It gives no discount on the deadline calculation. The compiler expands all four iterations, keeps a control value that guards their effects and checks that the function returns. The listing contains 97 instructions and reports 35 repeated literal loads avoided within the function. At 2 µs per instruction plus 30 µs for release, fixed work and commit, the bound is 224 µs.

The [batch example](../programs/batch.cw) uses both loop transfers. With `pending([80, 255, 7, 0])` the answer is 87. The value 255 marks a vacant slot, so `continue` skips it. A zero ends the batch. The postcondition sums the sizes of all occupied slots before that first zero, independent of how the loop is written.

### Contracts

Write `budget N ops`, then zero or more `requires { … }` and `ensures { … }` clauses after the result type. A function without clauses is legal. The guarantees for such a function cover structural and range safety, without inventing a requirement for which value it should return.

A precondition restricts arguments and previous state. At a public boundary a false precondition produces a refusal. At an internal call the caller must establish the callee's precondition on every active path. Each `assert expression;` must hold when reached. An active assertion or postcondition failure is a fault. A postcondition sees the arguments, the state **before** the call, the value `result` and any proposed state named by `after(name)`. A direct step’s return is available as `result(alias)`. Ordinary locals stay out of scope.

The cost of a definition includes its expanded callees and contract checks. The budget counts instructions in the checked register program. It is not a time unit. For [the four-tap filter](../programs/filter.cw), the postcondition uses symmetry to state the weighted sum in pairs. In the example profile this gives 42 operations and a 114 µs bound. Expanding the postcondition as four independent products gives 44 operations and a 118 µs bound. At 18 µs of release jitter instead of 10 µs, these bounds rise to 122 µs and 126 µs. Only the first meets the original 125 µs deadline. [The regression test](../tests/explore.rs) builds both versions from the same source.

### State and composition

A `state` declaration at the beginning of a function body has a constant initializer and persists across successful calls. Assignment changes the private working value immediately for subsequent statements. Publication commits all state and the return value together. A fault discards staged changes and resets the instance to its declared initial values.

```clockwing
fn difference(sample: i16) -> i32
    ensures { result == sample - previous }
    ensures { after(previous) == sample }
{
    state previous: i16 = 0;
    let delta = sample - previous;
    previous = sample;
    return delta;
}

fn velocity(point: [i16; 2]) -> [i32; 2]
    ensures { result == [result(dx), result(dy)] }
{
    let dx = step difference(point[0]);
    let dy = step difference(point[1]);
    return [dx, dy];
}
```

Calls to ordinary helpers are pure. A binding of the form `let dx = step difference(…);` creates a named child with private state. `dx` and `dy` retain independent previous samples. A step runs exactly once in an activation, outside branches and loops and before any possible return. Child state commits or resets along with its parent. There is no implicit shared instance behind a function name. A separate direct call to `difference` in the same test uses its own instance. See [motion.cw](../programs/motion.cw) and [nested instances](../projects/banks.cw).

There are two distinct obligations in `velocity`. Each child computes the difference from its own previous input. The parent must return the two child results in order. Swapping the elements would violate only the parent’s postcondition. A step name in `result(dx)` denotes the original return value. It is not a second invocation, and it gives no access to the child’s state. The clause leaves the choice of inputs to the two children unconstrained. The [external specification](specifications.md) checks that choice and proves the reconstruction of each coordinate over a whole history. It also proves a counterexample for two children reading the same axis.

### Restart a child on the current call

Consider a parser that sees one byte at a time. A marker on the first byte starts a new value even if an earlier value was interrupted. In [the decoder](../projects/decoder/decode.cw), the clause `let token = step collect(byte) restart if first;` makes the child consume that byte from its initial state. The caller, other instances and any counters outside the child keep their previous values.

```sh
clockwing eval projects/decoder/decode.cw 'decode(255,true)' 'decode(255,false)' 'decode(172,true)' 'decode(2,false)'
clockwing trace projects/recovery/parallel.cw 'parallel(15,100,false,false)' 'parallel(28,101,false,true)'
```

The first command ends in `Token.Done(300)`. In the second, the trace shows a `restart` for `l.child.prev`. Only this cell uses its seed on the second call. A restart of the parent would also affect `l.saved`. See the [complete rule and worked proof](recovery.md). Step arguments and the restart condition must be safe even when the caller has itself restarted. Add the cost of the new checks and selections to any explicit instruction budget.

### Tests

A `.cwt` file contains groups of expectations. Each group starts fresh. Calls within the group share their respective instances. `expect` checks a typed value. `accept` requires success and advances the stored state without comparing a return value. `refuse` accepts only a failed precondition. A parse error, out-of-range literal, unknown function or failed assertion still fails the test.

```text
test axes {
    expect velocity([5, -3]) == [5, -3];
    expect velocity([4, 3]) == [-1, 6];
    expect velocity([4, 3]) == [0, 0];
}
```

Save the preceding function pair and tests as `axes.cw` and `axes.cwt`. Run `clockwing test axes.cw axes.cwt`. These tests run with zero elapsed time and no I/O. To exercise stale data, overruns and malformed inputs, use [host replay](hosts.md) and [the target comparison](../research/programs.py).

### Step through a call

In the [editor](https://ox24.github.io/clockwing/editor.html?example=search&panel=trace), select **Trace calls**. Advance through the iterations in `find`. The body returns at the first matching position. Evaluation then moves to the postcondition, where the reduction checks that no earlier position matched. Change the key to one that is absent and compare the paths.

```sh
clockwing trace programs/search.cw 'find([5,1,2,1],1)' 'find([5,1,2,1],7)'
clockwing trace programs/motion.cw 'motion(Point{x:5,y:-1})' 'motion(Point{x:2,y:7})'
clockwing trace projects/mailbox/library.cwp 'mailbox(Action.Send,14)' 'mailbox(Action.Take,0)'
```

The motion trace shows `dx.previous` and `dy.previous`. Each child stages its new sample independently. Only the outer `commit` makes both changes persistent. To see the difference, add `assert p.y != 7;` just before the return in `motion` and run the two calls again, followed by `motion(Point{x:1,y:2})`. The second call now ends in `reset`. The third returns `Motion { dx: 1, dy: 2 }` because both histories returned to zero.

`eval`, `test` and `trace` check every call in two ways. A [source interpreter](../src/compiler/functions/interpret/) follows just the selected branches before loop expansion and control-flow rewriting. A register machine runs the compiled instructions. Their functional results, faults and persistent values must agree, including restoration of initial state on a fault. They share the parser, static checks and call inputs. Agreement on examples can expose translation errors but cannot establish equivalence for all programs.

The trace shows source execution. It does not show the number of instructions charged to a deployment. An early return can leave instructions in the static bound. To check a deadline, use the profile and proof commands below.

`trace` accepts 1 to 4,096 calls per invocation and up to 1 MiB of trace text. A modeled fault is an event so you can inspect recovery in the next call. A bad call, inconsistent execution or a trace above the limit fails the command. Use `test` to require particular results. For machine input use `trace FILE --frames CALL…`. Each row has four tab-separated fields. They give a one-based linked source line, zero-based call depth, event kind and detail. The human view uses the original filename and local line in a project.

## Relate the values of stored fields

```clockwing
fn rails(bit: bool) -> bool
    ensures { result }
{
    state positive: bool = false;
    state negative: bool = true;
    invariant { positive != negative }

    let valid = positive != negative;
    positive = bit;
    negative = !bit;
    return valid;
}

entry rails sporadic 5ms deadline 200us fallback false;
```

Each cell is Boolean, but only two combinations are valid. Write `invariant` after the local `state` declarations to state a relationship between them. The program can change one value and then the other. The relation must hold before the call and on all staged writes before commit. The compiler checks the initial values. Verification proves preservation, including updates from nested `step` instances. A detected fault discards staged writes and restores the seeds.

[Change an update and replay a failure](https://ox24.github.io/clockwing/invariants.html) or [verify a rolling sum](invariants.md#a-rolling-sum). The latter uses both an array and a cached total. With four samples the checks add ten instructions. Repeat the deadline check whenever you add a clause.

## Bound the effect of stored data

```clockwing
type Delta = int[-255..=255];

fn difference(sample: u8) -> Delta history 1
    ensures { result == sample - previous }
    ensures { after(previous) == sample }
{
    state previous: u8 = 0;

    let delta = sample - previous;
    previous = sample;
    return delta;
}

entry difference every 750us deadline 120us fresh 500us fallback 0;
```

Here `history 1` means that the final result is fixed by the last two argument values whenever both calls succeed. This is stronger than counting the number of cells. One cell that keeps a running maximum can retain an input indefinitely. One private byte that is overwritten by the current argument can affect at most the next return in this program.

Try `clockwing verify projects/trend/difference.cw`. Now change the declaration to `history 0` and use `clockwing check` on the edited file. The compiler points to `previous`. Use the [delay line](../projects/delay) for a size-dependent bound. Its `history N` sits after the result type, before the postconditions. A declared operation budget goes before `history`.

An initializer can be a valid sample value. Use `state previous: u8? = none(u8);` when the absence of an earlier sample must be visible to the caller. The [restart example](../projects/restart) uses this pattern for the first successful call after a fault.

See [history contracts](history.md) for proof details. A [route](routes.md) has a distinct limit in microseconds on the oldest contributing sample at handoff.

## Release and completion

A library has no entry. A deployable file ends with one entry. Select one of these declarations for the function above.

| Entry | Meaning |
| --- | --- |
| `entry velocity deadline 150us fallback [0; 2];` | Bound one invocation from release to handoff. No assumption on how often it is called. |
| `entry velocity every 1ms deadline 150us fallback [0; 2];` | A periodic job with a relative deadline measured from the nominal release. |
| `entry velocity sporadic 1ms deadline 150us fallback [0; 2];` | An event handler. Consecutive releases of this handler must be at least one millisecond apart. No upper bound on the gap is implied. |

Use positive whole durations in `us`, `ms` or `s`. An optional `fresh 100us` before `fallback` limits the age of the current arguments at handoff. It defaults to the deadline. The deadline must not exceed the period or minimum separation when one is present. A periodic job with a local snapshot counts age from wake-up. For calls and sporadic jobs, arguments already age during the start delay. See [deadline and data age](verification.md#deadline-and-data-age) for the two inequalities. For periodic communication the host profile can account for upstream release, delivery and clock offsets. The profile does not make an application thread run.

For a local entry the example [host](../profiles/local.host) reserves 10 µs for release jitter, 10 µs for fixed work, 2 µs per expanded instruction and 10 µs for the final commit. For `maximum` the bound is 10 + 10 + 2 × 32 + 10 = **94 µs**. A deadline of 94 µs is accepted, 93 µs is refused. These are assumptions in a model. A hard deadline on actual hardware requires defensible worst-case bounds for processing, preemption, runtime services, transfer and publication. An observed mean, an operation count and a runtime overrun check cannot supply those bounds.

The runtime checks validity, sequence, input ranges and the entry preconditions. On a completed call, it checks elapsed time and age with the reserved commit tail included. A fault returns the declared fallback and a separate fault code, even when the fallback also happens to be a normal return value. A job that never gets CPU time cannot run its fallback. An independent timeout or output mechanism may be required. Read [failure handling](guard.md), [periodic deployment](systems.md), [sporadic FIFO deployment](events.md) and [communication paths](routes.md) before treating a local result as a system claim.

### Simulate timed calls

The [motion example](../programs/motion.cw) keeps one history per axis. The first two calls in [its script](../programs/motion.cwr) run normally. The third publishes exactly at the deadline. The fourth misses by one microsecond. The fifth uses the initial histories because the late call reset the entire instance.

```sh
clockwing simulate programs/motion.cw profiles/local.host programs/motion.cwr
```

```text
1 · Ok · Motion { dx: 8, dy: 3 }
2 · Ok · Motion { dx: 1, dy: -2 }
3 · Ok · Motion { dx: 3, dy: 5 }
4 · Late (fallback, state reset) · Motion { dx: 0, dy: 0 }
5 · Ok · Motion { dx: 5, dy: 6 }
```

Each nonempty line of a `.cwr` file calls the entry once. Add a `//` comment or prefix a call with six unsigned integers and `|`. For example, `3 3 1 0 10 141 | motion(Point { x: 30, y: 40 })` supplies the expected sequence, received sequence, validity flag, age at the snapshot, start offset and completion check offset. Both offsets are relative to the same release. The last three fields are in microseconds. The runtime reserves another 10 µs for commit under this host. The completion check can detect a miss. It cannot retroactively deliver an output by its deadline.

By default the two sequence numbers equal the zero-based call index. Validity is 1, age is zero, start is the host jitter bound and the check occurs at the response bound less the commit allowance. The simulator checks the host first. Explicit stamps can then violate its assumptions for fault injection. There is no wall clock, arrival schedule or interference model in this replay. See [events](events.md) for admission across multiple event sources.

Use `--frames` for a tab-separated trace. Each row contains the six input fields, numeric status, two 128-byte images in hex and the readable result. The [web editor](https://ox24.github.io/clockwing/editor.html) also runs the compiled WebAssembly and compares its status and all output bytes on every call.

## Multiple files

The [mailbox project](../projects/mailbox/) combines a fixed queue, an enumeration of operations and a result with an optional payload. The same library backs a periodic and an event-driven application. To inspect its event-driven form, open [arrival.cwp](../projects/mailbox/arrival.cwp).

```text
source types.cw
source storage.cw
source mailbox.cw
source arrival.cw
```

The project lists one to sixteen distinct files in dependency order. Use local lowercase filenames beginning with a letter. Digits and underscores are allowed after the first character. Device names, paths, links to external directories and duplicate files are refused. A `#` introduces a manifest comment. A single line feed follows the exact bytes of each input in the combined text, including the last. Ordinary top-level declarations share one namespace across these files. Named modules introduce local function scopes. There are no build scripts or implicit imports.

```sh
clockwing test projects/mailbox/library.cwp projects/mailbox/cases.cwt
clockwing verify projects/mailbox/library.cwp
clockwing check projects/mailbox/periodic.cwp profiles/local.host
python tools/review_library.py projects/mailbox/library.cwp
clockwing verify projects/mailbox/arrival.cwp profiles/local.host --emit queue-build
python tools/review.py projects/mailbox/arrival.cwp profiles/local.host queue-build/program.wasm
clockwing link projects/mailbox/arrival.cwp queue.cw
```

A verified project binds the manifest, original files in order and linked bytes. Changing a comment can preserve the guest bytes while invalidating a prior source identity certificate. Exported projects retain the original sources under `units/`. The `link` command writes a new standalone file for tools that consume only `.cw`, including system manifests. A proof about that standalone file alone does not establish its provenance.

## Publish a module

Use a module when callers need a stable name for a function and its helpers should stay local. Save this file as `digits.cw`. Each input contributes seven low bits. The two digits form one unsigned integer.

```clockwing
module Encoding {
    fn low(x: u8) -> u8 { return x % 128; }

    export fn decode(b: u8) -> u8
        ensures { result < 128 }
    {
        return low(b);
    }
}

import Encoding.decode as digit;

fn pair(high: u8, low: u8) -> u16
    ensures { result < 16384 }
{
    return digit(high) * 128 + digit(low);
}
```

```sh
clockwing eval digits.cw 'pair(129, 2)'
clockwing eval digits.cw 'Encoding.decode(129)' 'digit(129)'
clockwing inspect digits.cw
clockwing verify digits.cw
```

The first expression returns 130. The next two calls each return 1. Calling `Encoding.low(129)` directly is an error. The name `low` in `pair` is an ordinary parameter. Resolving imports changes only the target of a function call.

### What crosses the boundary

- Inside a named module, `fn` is private and `export fn` is public. Declare the module before a top-level function or import. Types and constants declared earlier in the enclosing source are shared. A named module can contain imports and functions. Publish at least one of its own functions.
- Write `import Encoding.decode;` or give it an alias. An import names one export of a completed, earlier module. It never republishes that export. A second binding of a local name is an error. Calls in a function body, including `step` and size applications, use the local spelling. The same applies to `entry`.
- Each module opens a new function scope and closes it at `}`. Two modules can share both helper and export spellings. Files and modules are independent. The manifest orders original source bytes. Adding a file alone does not make a new module.
- In the CLI and test files, call `Encoding.decode(...)` by its public name or use a top-level import. Qualified and imported calls share one state history per definition and size. Distinct `step` bindings each have private state. A new test group starts from initialization.
- `inspect` lists public exports and top-level functions. `check FILE` and `verify FILE` include private functions, unused definitions and all declared sizes. Traces can display private calls. Visibility controls name resolution, not confidentiality. There is no runtime module lookup.
- An exported regression must call a public function. When a private helper violates a contract, explore an exported caller that reaches it. An inaccessible or unreachable case may fail verification without yielding a replay.

[Inspect the two measurement libraries](https://ox24.github.io/clockwing/editor.html?example=features&panel=functions). Each defines its own `normalize` and exports `measure`. The [client](../projects/features/main.cw) imports them as `peak` and `travel`. For a three-sample call the model gives 196 µs against a 200 µs deadline. Four samples require 252 µs. Follow the [independent proof and regression exercise](../projects/features/) to check the computation even if the public contract only specifies ranges.

## Verify a library in two projects

Use `clockwing verify projects/wire/pixel.cwp --with projects/wire/elapsed.cwp` to verify a common decoder, a display encoder and a counter reader in one session. The [assignment table](reuse.md) shows the four earlier definitions Lean can use again. The two entry points have distinct costs. [Change a postcondition](https://ox24.github.io/clockwing/proofs.html?change=contract#plan) to see how a correct additional check can cause a deadline refusal.

## Limits of this implementation

| Resource | Current bound |
| --- | --- |
| Source or linked module | 64 KiB, 16,384 tokens, 128 top-level declarations including the entry, 48 characters per identifier |
| Modules | Up to 16 named modules, at most 128 functions and imports per module. The global 128-function limit includes private functions and every size. |
| Size parameters | One per function, 1 to 32 consecutive sizes between 1 and 128, at most 128 functions after expansion |
| Types | 128 scalar components, eight levels, 32 cases per enum |
| Expansion | 12 nested calls and 128 expanded calls per definition, 1 to 128 possible positions per loop or reduction, 8,192 expansion steps and at most 32 guarded continuations in one statement list |
| Executable program | 1,024 requests before sharing and 256 retained instructions, including preconditions, assertions and postconditions |
| Persistent state | 16 scalar cells per structured instance tree |
| ABI | Separate 128-byte argument and result images. Booleans take one byte. Integers and enum tags take four little-endian bytes. Option tags are Booleans. An enum stores its tag and, in declaration order, a slot for each case with data. Nested values use the same rules. |
| Workspace | 1,280 bytes for the reference machine. The direct WebAssembly guest reserves one 64 KiB page. The host, stack and execution engine require separate accounting. |

The most restrictive applicable limit wins. For example, an array of 64 integers is a valid local value. Passing it as an entry parameter would need 256 bytes. Even non-deployed functions currently use the same test ABI. Expansion removes calls and loops. Execution uses fixed offsets and no guest heap, recursion, threads, blocking I/O or unbounded iteration. The compiler, editor, test harness and proof checker allocate offline.

Integer intervals deliberately reject some mathematically safe programs. An inconclusive solver response, failed Lean tactic or exceeded compiler limit supplies no certificate. A rejected proof attempt alone is not a counterexample. See [the language grammar](syntax.md), [the verification architecture](verification.md) and [the lower-level task and block notation](language.md).
