<picture>
  <source media="(prefers-color-scheme: dark)" srcset="brand/banner-dark.svg">
  <img alt="Clockwing" src="brand/banner.svg" width="100%">
</picture>

# Clockwing

**Clockwing is a programming language for hard real-time systems with machine-checkable contracts.**

Write a function, specify which results it may return and test it with ordinary values. When the function has to run on a deadline, give it an `entry`. The compiler checks the work and storage bounds and emits a fixed-memory WebAssembly module. A separate Lean checker reads the source, host assumptions and actual module to verify the result.

[Try Clockwing](https://ox24.github.io/clockwing/editor.html) · [Read the paper](https://ox24.github.io/clockwing/clockwing-language.pdf) · [Download the tools](https://github.com/Ox24/clockwing/releases/latest) · [Language guide](docs/functions.md) · [Grammar](docs/syntax.md) · [Verification](docs/verification.md) · [Architecture](#design-decisions) · [Roadmap](#development-roadmap) · [Research](research/README.md)

> [!CAUTION]
> **Research preview**
>
> Clockwing is a research preview for isolated tests with simulated I/O. Do not connect it to live machinery or use it for production or safety-critical control. A proof applies only to its stated model and assumptions. It does not certify a physical system.
>
> Review the tools, examples and generated code before running them. You run them at your own risk. To the extent permitted by applicable law, the authors and contributors provide Clockwing without warranty and accept no liability for loss or damage arising from its use, including code execution. Mandatory rights and liabilities remain unaffected.

**Hard real-time scope.** Every admitted invocation must finish by its deadline, including any required fault response. The proof is conditional on explicit worst-case bounds for execution, scheduling, interference and I/O. The example profiles use hypothetical numbers. Hardware timing needs independent validation on the intended target.

## Start a project

[Open the starter project](https://ox24.github.io/clockwing/editor.html?example=start&panel=tests) or run these commands with the CLI on your path.

```sh
clockwing new demo
cd demo
clockwing test main.cw main.cwt
clockwing check app.cwp example.host
```

Edit the function in `main.cw` and the tests in `main.cwt`. The [project guide](projects/start/README.md) shows how a missing clause can weaken the contract while all five tests keep passing. Change `entry.cw` to check another deadline without editing the algorithm.

## Write a function

[maximum.cw](programs/maximum.cw) computes the greatest of four signed integers. Its first contract requires an upper bound. Its second requires the answer to occur in the array. Together they determine exactly one value.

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

Open [the editor](https://ox24.github.io/clockwing/editor.html?example=maximum) or run these commands from a checkout or extracted kit with `clockwing` on the path.

```sh
clockwing inspect programs/maximum.cw
clockwing fmt programs/maximum.cw --check
clockwing eval programs/maximum.cw 'maximum([8, -3, 5, 2])' 'maximum([-8, -3, -5, -2])'
clockwing test programs/maximum.cw programs/maximum.cwt
clockwing check programs/maximum.cw
```

The calls return `8` and `-2`. Try initializing `best` to `0` in a copy. The program still type checks. The negative array now breaks its second contract.

## Choose a proof

```sh
clockwing verify programs/maximum.cw
python tools/review_library.py programs/maximum.cw
clockwing contract programs/maximum.cw --require-unique
clockwing check programs/maximum.cw profiles/local.host
clockwing verify programs/maximum.cw profiles/local.host --emit checked-maximum
python tools/review.py programs/maximum.cw profiles/local.host checked-maximum/program.wasm
```

| Question | What the check establishes |
|---|---|
| Is the implementation correct? | `verify FILE` checks **every definition**, including unused helpers, against its stated requirements. This also works for a library without an entry. |
| Can projects share a proof? | [`verify A --with B`](docs/reuse.md) checks two to eight documents together. Lean can reuse proofs of matching helpers within that session. Every entry and deployment requires its own check. |
| Can a reviewer check the definitions from source alone? | [`review_library.py`](docs/verification.md#review-every-function-from-source) uses a fixed Lean proof. It accepts a single module or a multi-file project and needs no Clockwing compiler or Z3. |
| Is the specification precise? | `contract FILE --require-unique` checks that the specified result is determined. Delete just the second `ensures`. The same code remains correct, yet the specification now allows `9` for the first call. [Try both specifications](https://ox24.github.io/clockwing/#proof). |
| Can it meet the deadline? | `check FILE HOST` applies the host prices. Here 32 instructions at 2 µs plus 10 µs each for start, fixed work and publication give **94 µs**. A 94 µs deadline is admitted. A 93 µs deadline is refused. |
| Which executable does the proof cover? | `verify FILE HOST --emit DIR` checks the selected entry and saves the direct WebAssembly, source, profile, proof and report in a new directory. A reviewer can check the original files and delivered bytes independently with `tools/review.py`. |

Proof commands need Z3 and Lean. The fixed reviewer uses Python and Lean from a trusted checkout. It never needs a proof script from the producer. The [verification guide](docs/verification.md) distinguishes executable checks, proof obligations and environmental assumptions.

### Check a library used by two programs

```sh
clockwing verify projects/wire/pixel.cwp --with projects/wire/elapsed.cwp --plan
clockwing verify projects/wire/pixel.cwp --with projects/wire/elapsed.cwp
```

A [display encoder and a counter reader](projects/wire) share a decoder for little-endian words. The first command lists proposed proof assignments. The second proves all ten definitions with six fresh checks and four uses of earlier proofs. Both projects keep their own entry point, timing assumptions and WebAssembly file. [Edit the library and see what changes](https://ox24.github.io/clockwing/proofs.html).

## Reproduce a counterexample

[Try the repair exercise](https://ox24.github.io/clockwing/editor.html?example=window). A function should detect three consecutive true inputs. It checks the two stored bits and forgets the current one. The checker finds an invalid return. Clockwing then searches for ordinary calls that establish the required state.

```sh
clockwing explore projects/window/broken.cw --save-case failed.cwt
clockwing test projects/window/broken.cw failed.cwt
clockwing refute projects/window/broken.cw failed.cwt
clockwing test projects/window/fixed.cw failed.cwt
clockwing verify projects/window/fixed.cw
```

Run these commands separately. **The first two should fail.** The first writes a new [test](projects/window/sequence.cwt). The second fails at `push(false)` after two `push(true)` calls. `refute` succeeds when Lean establishes the violation from initialization. The repair passes both the test and its functional proof.

A saved `accept` call requires success. Add `expect` checks for specific answers. The [full example](projects/window) proves why losing a stored bit can pass the original regression, how two more clauses prevent that mistake and why the change requires a fresh deadline check.

## Write programs with control flow and state

[search.cw](programs/search.cw) uses a bounded loop with an early return. The return type distinguishes absence from a match at index zero. The postcondition rules out returning a later duplicate.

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
clockwing eval programs/search.cw 'find([5,1,2,1],1)' 'find([5,1,2,1],7)'
clockwing trace programs/search.cw 'find([5,1,2,1],1)'
clockwing explore programs/search.cw
clockwing simulate programs/motion.cw profiles/local.host programs/motion.cwr
clockwing test projects/mailbox/library.cwp projects/mailbox/cases.cwt
```

The search returns `some(1)` and `none`. [Step through the first call](https://ox24.github.io/clockwing/editor.html?example=search&panel=trace) to see why it never visits the second match. The [source interpreter](docs/functions.md#step-through-a-call) and compiled register machine check one another on every `eval`, `trace` and test call. Exhaustive exploration covers all 32,768 inputs. The motion replay exercises independent histories, a handoff exactly on time and a late call that resets both histories. The mailbox tests exercise a queue across multiple calls.

| Example | What to look for |
|---|---|
| [Ordered fold](projects/fold/) | Carry a typed value through a sequence. Check a prefix minimum, four decimal digits and a 128-position range. |
| [Streaming decoder](projects/decoder/) | Use `let token = step collect(byte) restart if first;` to start a new value on the current byte. [Interrupt a stream](https://ox24.github.io/clockwing/recovery.html) and [prove the round trip](projects/decoder/RoundTrip.lean.inc). |
| [Independent state](projects/recovery/parallel.cw) | Restart one child or its whole subtree. [Observe both branches](https://ox24.github.io/clockwing/recovery.html#scope) and [check sibling independence](projects/recovery/Parallel.lean.inc). |
| [Two endpoints](projects/recovery/) | Recover from a broken sequence. [Compare duplicates, gaps and deadline faults](https://ox24.github.io/clockwing/recovery.html#messages) and check which previous data can affect the first output. |
| [Two independent libraries](projects/features/) | Import two functions named `measure`. [Navigate both modules](https://ox24.github.io/clockwing/editor.html?example=features&panel=functions) and [check a stronger specification](projects/features/Specification.lean.inc). |
| [Matrix transpose](programs/transpose.cw) | Build rows with nested `map` expressions. [Trace one column](https://ox24.github.io/clockwing/editor.html?example=transpose&panel=trace) and [check the signed range and shape rules](docs/functions.md#build-an-array-with-map). |
| [Edit distance](programs/edit.cw) | Update a dynamic programming row in place. [Try an answer allowed by the contract](https://ox24.github.io/clockwing/editor.html?example=edit&panel=contract) and [prove the minimum](programs/Edit.lean.inc). |
| [Buffer centering](programs/center.cw) | `fn center[N in 1..=4]` works at four lengths. [Inspect the signatures](https://ox24.github.io/clockwing/editor.html?example=center&panel=functions), call `center[3]([2,-7,0])` or [check the entire family](docs/functions.md#reuse-a-function-across-buffer-sizes). |
| [Buffer parsing](programs/segments.cw) | Compute `N + 1` boundaries, require an index in `0..=N - 1` and distinguish an empty item from a truncated message. [Check a budget that depends on the buffer size](docs/functions.md#calculate-types-and-budgets). |
| [Running totals](programs/prefix.cw) | Input-dependent loop bounds, indexed writes, a nested sum and a [proof of the iteration rule](proofs/Iterations.lean) |
| [Typed requests and replies](programs/credit.cw) | Bind a quantity to a case, return the amount missing on refusal and prove how the balance changes. [Try a different reply](https://ox24.github.io/clockwing/editor.html?example=credit&panel=contract) |
| [Resource ownership](programs/slots.cw) | Nested `match` blocks, independent state updates, an early return and a contract protecting the untouched slot. [Follow the decisions](https://ox24.github.io/clockwing/editor.html?example=slots&panel=trace) |
| [Integer encoder](programs/varint.cw) | A data-dependent `while` with a proved limit and writes to a fixed buffer |
| [Frame statistics](programs/frames.cw) and [image compositing](programs/blend.cw) | Records, arrays, reductions, range inference and integer products |
| [Channel reader](programs/channel.cw) | Recoverable index and arithmetic errors as values, with an [author's proof](programs/Channel.lean.inc) |
| [Sequence checker](programs/stream.cw) and [filter](programs/filter.cw) | Exhaustive enum cases, persistent state and history |
| [Motion](programs/motion.cw) and [mailbox project](projects/mailbox/) | Independent instances with `step` and reusable multi-file libraries |
| [Priority selection](programs/dispatch.cw) and [batch processing](programs/batch.cw) | Tie-breaking, `break` and `continue` with assertions over the result |

For a stronger claim, compare the code against an independent definition. The [Lean examples](docs/specifications.md) prove a centering formula at all four declared sizes, establish equivalence to a standard first-index search and show that the differences returned by `motion` reconstruct the last point over an arbitrary finite history. Four deliberately edited programs still satisfy their own contracts. Lean proves concrete counterexamples to their external specifications.

## Choose how the program runs

The [mailbox library](projects/mailbox/library.cwp) has no timing policy. Its [periodic](projects/mailbox/periodic.cwp) and [sporadic](projects/mailbox/arrival.cwp) projects supply different entry declarations. An entry with only a deadline describes an isolated call. It makes no claim about how quickly two calls can arrive.

```sh
clockwing check projects/mailbox/periodic.cwp profiles/local.host
clockwing events events/streams.cws --simulate events/arrivals.txt
clockwing events events/streams.cws --verify
clockwing system systems/control.cws --verify
```

A local deadline check leaves a scheduling question when other work uses the same processor. The [periodic model](docs/systems.md) checks fixed reservations. The [event model](docs/events.md) checks a queue of sporadic handlers. Use [mixed deployments](docs/mixed.md) when periodic and sporadic work share a FIFO queue. All three cover fault paths.

```sh
clockwing mixed events/mixed.cws --verify
clockwing mixed events/overload.cws --witness events/tie.txt --verify
```

The first command proves the three deadlines for every legal arrival order under the supplied assumptions. The second proves **a deadline miss** in a different deployment. In that case the event and periodic job each pass their local checks. Dispatch alone can force the periodic job to start 2 ns after its deadline. [Inspect both proofs](https://ox24.github.io/clockwing/mixed.html) and [reverse the tie](https://ox24.github.io/clockwing/mixed.html?case=miss) to see why a refused upper bound and a concrete miss are different.

## Carry a typed value through a sequence

The initial value after `with` is available before the first item. The body computes the next value. In this example the order of the four digits determines the result.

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
clockwing verify projects/fold/decimal.cw
clockwing check projects/fold/decimal.cw profiles/local.host
```

The intermediate values are 0, 1, 10, 109 and 1093. The type constrains every update. Under the example profile the response bound is 78 µs. A 77 µs deadline is rejected. [Step through the evaluation](https://ox24.github.io/clockwing/editor.html?example=decimal&panel=trace) or [carry an optional record](docs/folds.md#keep-the-first-minimum) to find the first minimum in a prefix.

## Share a pure calculation

A helper can be used by several parts of the same program. In the [pulse detector](projects/pulse/pulse.cw), two consumers need the same power samples.

```clockwing
shared fn power(i: i8, q: i8) -> int[0..=32768] {
    let p = i * i + q * q;
    assert p >= 0;
    return p;
}
```

The compiler reuses a value only when the guard, inputs, concrete function and state owner match. Every assertion still runs. [Open View IR](https://ox24.github.io/clockwing/editor.html?example=pulse&panel=ir) to follow request 39 to its earlier calculation at register 8. The proof checks the entire assignment against a separate expansion of the source.

```sh
./clockwing ir projects/pulse/pulse.cw --slots
./clockwing verify projects/pulse/pulse.cw
./clockwing verify projects/pulse/pulse.cw profiles/local.host --emit checked-pulse
python tools/review.py projects/pulse/pulse.cw profiles/local.host checked-pulse/program.wasm
```

With [the example host](profiles/local.host), the response bound drops from 194 to 146 µs. A 146 µs deadline is admitted with no margin. A 145 µs deadline is refused. The [sliding-window example](projects/pulse/windows.cw) requests 542 operations, retains 248 and executes all 64 assertions. See the [semantics and independent checks](docs/sharing.md).

## Restart part of a program

A stateful call reads its own previous values. Add `restart if` to initialize just that call and its descendants before processing the current input. Other calls keep their own history. In [decode.cw](projects/decoder/decode.cw) an interrupted prefix can be followed immediately by the first byte of a new value.

```sh
clockwing eval projects/decoder/decode.cw 'decode(255,true)' 'decode(255,false)' 'decode(172,true)' 'decode(2,false)'
clockwing verify programs/varint.cw --with projects/decoder/decode.cw
clockwing check projects/decoder/decode.cw profiles/local.host
python tools/test_recovery.py --kit --full
```

The replies are `More`, `More`, `More` and `Done(300)`. The group command verifies the declared contracts. The final command in a release kit also checks the round-trip theorem, including unfinished prefixes, and independently reviews the compiled examples. Omit `--kit` in a built checkout. [Try the programs and follow the verification steps](https://ox24.github.io/clockwing/recovery.html).

## Prove a state invariant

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

The two flags must be complementary. The function can change them in successive assignments. Both initial values and all staged updates must satisfy the relation. The compiler checks initialization. Lean proves preservation and checks that the decoded guest maintains the invariant through successful calls, pending calls and fault resets.

```sh
clockwing verify projects/rolling/rails.cw
clockwing verify projects/rolling/rolling.cw profiles/local.host --emit checked
python tools/review.py projects/rolling/rolling.cw profiles/local.host checked/program.wasm
```

[Replay a broken update](https://ox24.github.io/clockwing/invariants.html?version=wrong), [edit the running total](https://ox24.github.io/clockwing/editor.html?example=rolling) or read the [proof rules](docs/invariants.md). The four-byte entry uses five cells and 48 instructions. It meets a 126 µs deadline under the example profile. Lowering the deadline to 125 µs fails admission.

## Bound the history of a result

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

`history 1` allows the previous call to affect the returned value. When two executions have the same last two arguments and those calls succeed in both, their final results must agree. Changing the declaration to `history 0` fails. The compiler points to the cell that carries the older byte.

```sh
clockwing test projects/trend/difference.cw projects/trend/difference.cwt
clockwing verify projects/trend/difference.cw
clockwing route projects/trend/trend.route --lineage projects/trend/second.trace
clockwing route projects/trend/trend.route --verify
```

The last two commands check a [three-node deployment](projects/trend). At the third handoff the latest sample is 978 µs old. A sample aged 1,978 µs still affects the decision. [Compare the two runs](https://ox24.github.io/clockwing/history.html), [write a delay line](projects/delay) or [handle loss explicitly](projects/restart). The [proof rules](docs/history.md) distinguish a bound on calls from a bound on elapsed time.

## Design decisions

Clockwing has its own grammar, type system, evaluation rules and compiler. Rust implements the compiler and reference runtime. The direct WebAssembly backend emits bytes without a Rust or C source translation. Generated Rust is a separate, tested target.

- **Bounded work.** Calls expand without recursion. Loops have finite bounds. Arithmetic must stay in range. A conditional can direct control flow without reducing the charged worst-case work.
- **Explicit storage.** A function owns its state. A successful invocation commits its output and new state together. The guest uses no heap and one fixed 64 KiB memory. Account separately for the engine, stack, host and queues.
- **Two kinds of failure.** Optional values handle expected failures in the program. A detected runtime fault discards staged changes, resets state and requests the entry's fallback. A late fallback remains a deadline miss.
- **Checkable evidence.** The proof chain ties the source and assumptions to a particular direct module in a restricted machine model. Real processor timing, operating system behavior, drivers and physical I/O need separate evidence.

Read the [design rationale](docs/models.md), [implementation limits](docs/functions.md#limits-of-this-implementation), [comparison with Rattle and AnTT](docs/rattle.md) and [architecture](docs/design.md). The [I/O tutorials](docs/tutorials.md) cover explicit port layouts, distributed control, sampled timers and stopped tasks. The [host experiments](docs/domain.md) include C, EtherCAT and emulated ARM. [Editor support](editors/README.md) is available for VS Code.

## Development roadmap

**[Clockwing 0.8.10](https://github.com/Ox24/clockwing/releases/tag/v0.8.10)** adds [typed folds](docs/folds.md) over arrays and bounded ranges. In [five comparisons with explicit loops](research/results/folds.json), both forms produced identical WebAssembly. They agreed across 27,234 valid calls, 388 assertion failures and 10 late completions. The [Lean proof](proofs/Iterations.lean) covers evaluation order, empty selections and the first error.

The [0.8.9 release](https://github.com/Ox24/clockwing/releases/tag/v0.8.9) adds [scoped restart](docs/recovery.md). It checks a [round trip between two programs](projects/decoder) for all 65,536 unsigned 16-bit integers. [Two communicating endpoints](projects/recovery) demonstrate when the first difference after loss is valid. The studies cover 1,000 message histories and 8,192 pairs of deliveries under specified timing assumptions.

The [0.8.8 release](https://github.com/Ox24/clockwing/releases/tag/v0.8.8) adds [proof reuse across projects](docs/reuse.md) and an [independent checker](tools/review_group.py). In [512 source pairs](research/results/reuse.json), the conservative rule reused 120 of 896 matching helper definitions. Native and browser executions agreed across 131,072 simulated calls.

The [0.8.7 release](https://github.com/Ox24/clockwing/releases/tag/v0.8.7) adds `shared fn` and a [proof of register reuse](proofs/Sharing.lean). In [88 program pairs](research/results/sharing.json), 48 programs used fewer instructions and 40 produced identical guests. All 35,200 simulated calls agreed on results and fault codes. Under illustrative prices, 40 programs met an 80 µs deadline after sharing, up from 20.

The [0.8.6 release](https://github.com/Ox24/clockwing/releases/tag/v0.8.6) adds [state invariants](docs/invariants.md) and a [proof about the decoded WebAssembly guest](proofs/Clockwing/GuestState.lean). A [finite study of 2,916 programs](research/results/invariants.json) distinguishes 1,098 inductive predicates, 1,728 reachable failures and 90 predicates that required strengthening for induction.

The [0.8.5 release](https://github.com/Ox24/clockwing/releases/tag/v0.8.5) adds source-level history contracts and a trace of sample origins across communication links. In the [finite-state study](research/results/retention.json), 1,029 of 1,050 true claims passed. The checker refused 21 valid claims and accepted no false claim among 2,187 declarations. The [loss and recovery study](research/results/lineage.json) compared 73,450 jobs across 522 traces.

The [0.8.4 release](https://github.com/Ox24/clockwing/releases/tag/v0.8.4) combines periodic and sporadic jobs on one processor. The [admission proof](proofs/Clockwing/Mixed.lean) checks per-job response and queue capacity. A [separate proof](proofs/Clockwing/Miss.lean) verifies a missed deadline from an exact release trace. The [independent calendar](research/results/mixed.json) compared 67,404 releases across 7,169 traces.

The [0.8.3 module study](research/results/modules.json) compared 256 stateful programs with their flat equivalents. Every pair produced identical WebAssembly. Swapping the two imports changed the answers in all 240 pairs where the functions differed.

Clockwing supports typed functions, multi-file projects, contracts and deadline checks. The current backend expands bounded calls and loops. A structured program can use at most 1,024 requests, 256 retained instructions and 16 persistent scalar cells. Host memory, scheduling and I/O still need target-specific evidence.

| Stage | Work |
|---|---|
| Next · 0.8.11 | Check relationships between state cells across calls. Revisit the 21 conservative refusals in the history study. |
| Planned | Collect timing evidence on a documented target, improve proof reuse and verify larger programs. |
| Open research | Justify execution costs on a specific machine, compose timing across devices and verify larger programs without expanding every call. |

Small compatible changes ship as patches when the implementation, proof checks, examples, paper and tools agree. Each release records the tested revision, downloads and checksums. See the [support matrix and release cycle](https://ox24.github.io/clockwing/roadmap.html), [acceptance checklist and upgrade notes](docs/roadmap.md) and [release history](https://github.com/Ox24/clockwing/releases).

## Build and reproduce

```sh
rustup target add wasm32-unknown-unknown
lake build
python tools/build.py --verify
python tools/programs.py --full
python research/frontends.py --check
python research/programs.py --check
node research/events.mjs --check
node research/mixed.mjs --check
python tools/test_mixed_review.py
node research/local.mjs --check
node research/values.mjs --check
node research/variants.mjs --check
node research/control.mjs --check
node research/families.mjs --check
node research/maps.mjs --check
node research/replay.mjs --check
node research/modules.mjs --check
python tools/test_modules.py
python tools/test_case_review.py
python tools/test_library_review.py
python research/contracts.py --check --verify
python tools/test_docs.py
python tools/check_delivery.py --full
python tools/check_tracking.py
python tools/adversarial.py
python tools/test_project.py
python research/language.py --check
python research/origins.py --check
python tools/review_system.py systems/control.cws dist/systems/control --compare research/results/system-review.json
node research/blocks.mjs --check
node research/system.mjs --check
python research/study.py
python research/audit.py
python research/routes.py --check
node tools/test_route.cjs
node tools/test_timer.cjs
node tools/test_latches.cjs
python tools/site.py
```

Install Python 3.11+, Node 20+, Lean, Z3 and the [validation dependencies](validation/README.md) for the full sequence. It emits native and Wasm targets, compares results with independent oracles and checks generated proofs. To reproduce the [count experiment](research/results/paths.json), install the [validation dependencies](validation/README.md) and run `python research/paths.py --check`. Both Wasm backends also passed the [same corpus under Wasmtime](research/README.md#second-engine-check). Open `dist/offline/index.html` to try the workbench without a server. For a compile-only bare-metal ARM check, install `rustup target add thumbv7em-none-eabihf` and add `--arm` to the build command. Follow the [C, EtherCAT and ARM checks](docs/domain.md#c-and-ethercat-experiments) to run the compiled adapters. The [research log](research/README.md#device-latches-and-lost-writes-in-version-060) covers the 16,777,216 detector and loss pairs.

For a distributable compiler, use `python tools/toolchain.py --windows` with the Windows MSVC toolchain, or `python tools/toolchain.py --linux` with the x86-64 musl target and Rust's `rust-lld` linker. The build [remaps source paths](https://doc.rust-lang.org/rustc/remap-source-paths.html) for every local crate. The browser build checks the raw module before encoding and the offline package verifies the embedded copy. Run `python tools/test_toolchain.py` for the path and stale-file controls. See the [release checks](docs/roadmap.md#check-a-complete-release) for comparing the downloads with your reference build.

The [experiment record](research/README.md) separates language conformance, program behavior, verification and timing analysis. It includes independent checks of [compiler agreement](research/results/frontends.json), [size specialization](research/results/families.json), [program executions](research/results/programs.json), [timing and workspace limits](research/results/local.json), [shared service](research/results/events.json) and [specification changes](research/results/contracts.json). See also the [paper sources](paper/README.md) and [brand files](brand).

![A swallow reaches a timing edge over a factory riverbank.](brand/swallow.png)

Independent research by Timur Tasci. AI assistance and experimental limits are described in the research record.
