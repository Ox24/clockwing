<picture>
  <source media="(prefers-color-scheme: dark)" srcset="brand/banner-dark.svg">
  <img alt="Clockwing" src="brand/banner.svg" width="100%">
</picture>

# Clockwing

**Clockwing is a programming language for hard real-time systems with machine-checkable contracts.**

A program states what each task computes, how it responds to faults and when its output must be ready. The Rust compiler checks bounded arithmetic and memory use, then emits Rust or import-free WebAssembly. A finite explorer, Z3 and Lean check different properties of the program.

[Read the language paper](https://ox24.github.io/clockwing/clockwing-language.pdf) · [Learn the language](https://ox24.github.io/clockwing/) · [Open the workbench](https://ox24.github.io/clockwing/lab.html?task=thermal) · [Download the tools](https://github.com/Ox24/clockwing/releases/latest) · [Reference](docs/language.md) · [Proofs](docs/verification.md) · [Architecture](#design-decisions) · [Research](https://ox24.github.io/clockwing/#paper)

> [!CAUTION]
> **Research preview**
>
> Clockwing is a research preview for isolated tests with simulated I/O. Do not connect it to live machinery or use it for production or safety-critical control. A proof applies only to its stated model and assumptions. It does not certify a physical system.
>
> Review the tools, examples and generated code before running them. You run them at your own risk. To the extent permitted by applicable law, the authors and contributors provide Clockwing without warranty and accept no liability for loss or damage arising from its use, including code execution. Mandatory rights and liabilities remain unaffected.

**Hard real-time scope.** Every release must meet its deadline. The proof is conditional on explicit worst-case bounds for execution, scheduling, interference and I/O. The example profiles use hypothetical numbers. Hardware timing needs independent validation on the intended target.

## Write a periodic task

The following task switches a fan on at 65 and off at 55. The state variable prevents rapid switching between the two temperatures. The final line requires the fan to be on at 65 or above.

```text
task Thermal period 10000 deadline 200 fresh 220
input temp : int[-40, 125] at 0
state on : bool = false
output fan : bool at 0 fallback true

let run = temp >= 65 || (on && temp > 55)
next on = run
write fan = run
ensures temp < 65 || result(fan)
```

Times are in microseconds. The host releases this task every 10 ms. Its output must be ready within 200 µs. The current sample must be at most 220 µs old at handoff. The host reads and writes separate byte images, so the two ports can both start at zero.

## Verify the program

Extract a [CLI kit](https://github.com/Ox24/clockwing/releases/latest) and run from its root. Replace `./clockwing` with `.\clockwing.exe` on Windows. From a source checkout, use `cargo run --` in its place. The first two commands need only the compiler. For the proof steps add Lean 4.19.0 and Z3 4.15.3 to your path. The final independent review uses Python 3.11+, Lake and Lean.

```sh
./clockwing check examples/thermal.cw profiles/local.host
./clockwing prove examples/thermal.cw
./clockwing verify examples/thermal.cw profiles/local.host
./clockwing wasm examples/thermal.cw profiles/local.host fan.wasm
./clockwing attest examples/thermal.cw profiles/local.host fan.wasm
python tools/review.py examples/thermal.cw profiles/local.host fan.wasm
```

| Check | Expected result | A change that fails |
|---|---|---|
| `check` | 14 instructions, 1,280-byte workspace, response bounded by 58 µs | Set `deadline 57`. The compiler rejects the profile. |
| `prove` | 2 reachable states, 332 transitions | Replace `temp < 65` by `temp < 64`. From the initial state, 64 leaves the fan off. |
| `verify` | Z3 finds feasible inputs and no violation. Lean checks the register-level contract, layout and timing arithmetic. | The stronger postcondition gives Z3 an input of 64 and an old state of false. |
| `wasm` then `attest` | Lean independently reads the source and profile, expands blocks and checks the exact file against the program in a restricted WebAssembly model. | A different controller's bytes fail the identity check. |
| [`review.py`](docs/origin.md) | A fixed script checks the three files and exhibits a successful initial call, without using the compiler, Z3 or a submitted proof. | A task with `requires false` cannot supply this witness. |

The example [host](profiles/local.host) reserves 10 µs from release to snapshot, 10 µs of fixed work, 2 µs per instruction and 10 µs through handoff. The worst-case sum is `10 + 10 + 14 × 2 + 10 = 58` µs. The condition is inclusive. Try [58 µs](https://ox24.github.io/clockwing/lab.html?task=thermal&deadline=58) and [57 µs](https://ox24.github.io/clockwing/lab.html?task=thermal&deadline=57). A rejection means the model cannot guarantee the deadline. The proof does not measure a particular processor.

The postcondition above still permits a fan that always runs. In the [full contract](paper/examples/complete.cw), three additional clauses specify switch-off at 55, retention between the thresholds and agreement between state and output. This version has 30 instructions and a local response bound of 90 µs. [Edit the complete program](https://ox24.github.io/clockwing/project.html?project=complete).

## Check the specification itself

[Inspect all four choices at 60 degrees](https://ox24.github.io/clockwing/#contracts). With the previous fan off, the one-clause contract permits any combination of command and new state. Three clauses determine the output. The fourth determines what the program remembers.

```sh
./clockwing contract examples/thermal.cw --case 60,0
./clockwing contract examples/thermal.cw --verify
./clockwing contract paper/examples/complete.cw --state --require-unique
python tools/review_contract.py examples/thermal.cw --case 60,0 --alternative 1,0
python tools/review_contract.py paper/examples/complete.cw --state
```

The first command prints a table. The second proves there is a choice. The third requires a proof of agreement on all outputs and next states. The last two check the claims independently with Lean from the source bytes. [What agreement means](docs/contracts.md) explains why a contract that repeats a mistaken algorithm can still pass.

## Compose a program from blocks

A block has typed pins, its own state and executable contracts. Each `use` creates a separate instance. In [Merge](blocks/merge.cw) a selector gives two request lines their own history.

```text
block Confirm
input request : bool
input clear : bool
output ready : bool
state previous : bool = false
requires !request || clear
next previous = request
write ready = previous && request
ensures !result(ready) || clear
end
```

Inside the selector, `use w = Confirm(request = west, clear = clear)` and `use e = Confirm(request = east, clear = clear)` produce `w.ready` and `e.ready`. The compiler checks the pin types. The caller must establish each block’s precondition. Lean checks that the two histories use different state cells.

[Break the east interlock](https://ox24.github.io/clockwing/lab.html?task=merge&interlock=off) to see a one-release counterexample. Compare [two independent timer channels](blocks/pair.cw) and [two signed peak detectors](blocks/stereo.cw). Read the [block semantics](docs/language.md#reusable-blocks) and [source-to-file proof](docs/origin.md).

## Prove hard deadlines for several tasks

The [project editor](https://ox24.github.io/clockwing/project.html) builds a manifest, source files, host profiles, direct guests and a proof proposal as one project. Use Lean locally to check it. For the supplied [three-task system](systems/control.cws) in the CLI kit, run

```sh
./clockwing system systems/control.cws
./clockwing system systems/control.cws --check systems/generated/control
python tools/review_system.py systems/control.cws systems/generated/control
```

The first command reports the proposed bounds. The second verifies the files and proof. The third derives the claim independently from the data. In a checkout, generate a new directory with `cargo run --release -- system systems/control.cws --emit review-files` and use it in place of `systems/generated/control`.

| Task | Period | Latest handoff after release | Deadline |
|---|---:|---:|---:|
| Thermal | 10 ms | 32,252 ns | 200,000 ns |
| Merge | 1 ms | 32,924 ns | 180,000 ns |
| Pair | 1 ms | 33,732 ns | 200,000 ns |

These bounds use the exact guest operations, up to 128 byte accesses in each direction and hypothetical target prices. The processor must supply at least 4,000 ns of service in every 5,000 ns interval. Lean checks both sides of the last clock read and separates reservations for **all releases**. The resulting bounds can be tighter than the coarser profile arithmetic above.

[One nanosecond matters](docs/systems.md#the-fault-that-finishes-one-nanosecond-late). With a 58,000 ns deadline, a normal response can finish at 57,996 ns and a stale-input fallback at exactly 58,000 ns. Add one nanosecond to the publication cost. The normal response still succeeds, but a permitted fallback now finishes at 58,001 ns. [The counterexample](systems/Boundary.lean.inc) is proved using the actual file under the changed target model. [Inspect it](https://ox24.github.io/clockwing/project.html?project=late).

Read [the deadline theorem and deployment assumptions](docs/systems.md) or the [14-page language preprint](output/pdf/clockwing-language.pdf). The endpoint is host handoff. Physical actuation needs additional evidence.

## Design decisions

| Choice | Consequence |
|---|---|
| Synchronous tasks | Read one consistent snapshot. Stage all outputs and next state, then commit together. |
| Bounded integers and straight-line evaluation | Reject possible overflow, division by zero, iteration without a bound and blocking operations. |
| Fixed storage | The Rust `no_std` core needs no heap while executing. Account separately for the stack, immutable program and host buffers. Direct WebAssembly has one fixed memory page. |
| Executable contracts | Input, assertion, postcondition and timing checks remain active at runtime. A detected fault discards staged changes, resets state and requests declared fallback outputs. |
| Separate host profile | Reuse the program with a different execution or I/O model. Validate worst-case bounds for each deployment, including fault paths. |
| Separate proof artifacts | Recheck the source, host and actual binary without trusting the compiler. Model fidelity, engine behavior, dispatch and physical timing need target-specific evidence. |

The [language guide](docs/language.md), [verification guide](docs/verification.md) and [comparison with Rattle](docs/rattle.md) explain the design. Host adapters cover [PLC and PAC process images](docs/hosts.md), [distributed control](docs/routes.md) and [device timing](docs/domain.md). A late fallback is still a deadline miss.

## Input contracts and bounded arithmetic

This example takes a signed request and two limits. A reversed pair of limits selects the declared fallback. The postconditions check both the range and the preservation of requests that already fit.

```text
task Limit period 250 deadline 120 fresh 120
input request : int[-32768, 32767] at 0
input low : int[-2000, 0] at 4
input high : int[-100, 2000] at 8
output command : int[-2000, 2000] at 0 fallback 0
requires low <= high
write command = min(high, max(low, request))
ensures low <= result(command) && result(command) <= high
ensures request < low || request > high || result(command) == request
```

Install Rust 1.90 or later, or use the Windows or Linux CLI from the release. All kits contain the source and proofs. With the native Rust toolchain installed, `cargo test --workspace --locked --offline` works directly in an extracted kit. The compiler and kernel have no external crate dependencies. Task and host times use integer microseconds. The optional target pricing command uses nanoseconds.

```sh
cargo run -- check examples/limit.cw profiles/local.host
cargo run -- run examples/limit.cw profiles/local.host traces/limit.trace
cargo run -- prove examples/diverter.cw
cargo run --example line
cargo test --workspace --locked
```

The four rows produce −200, 100, 150 and a precondition fault with output 0. Try changing `min` to `max` in the outer expression and inspect the range diagnostic. [Five examples](examples) cover a peak detector, fixed-point filter, limiter, hysteresis controller and two-source diverter.

## Which command reaches the device?

[Drop a write](https://ox24.github.io/clockwing/domain.html) after the CPU offers fallback on time. On job 3 the gate still sees job 2 and its input may be 1,420 µs old. A stricter transport audit rejects this record. To try the clean and faulty logs locally, run

```sh
cargo run -q -- domain examples/diverter.cw profiles/pac.host devices/diverter.domain --audit devices/diverter.csv
cargo run -q -- domain examples/diverter.cw profiles/pac.host devices/diverter.domain --replay devices/loss.csv
cargo run -q -- prove devices/rank.cw
```

[Change the detector and losses](https://ox24.github.io/clockwing/domain.html?signal=111100111100&mask=12#observe). In this twelve-write example 256 patterns can produce the same command record. A co-latched bit leaves two possibilities. [Rank](devices/rank.cw) uses three bits to identify every loss in this example. [Seven consecutive losses on a constant command](https://ox24.github.io/clockwing/domain.html?signal=000000000000&mask=127#observe) show the limit. The [seven-page study](output/pdf/clockwing-latches.pdf) connects physical selection, counts and the checked WebAssembly file.

The [device guide](docs/domain.md) covers Rust, the C ABI, an IgH EtherCAT status adapter and an emulated Cortex-M4. All examples use synthetic data. There is no live master or certified runtime.

## A two-millisecond delay

```text
delay stable = present for 2000 within 3115
rise began = stable
fall ended = stable
```

[Settle](timed/settle.cw) runs every millisecond. Three high readings at 10, 1,005 and 2,000 µs span only 1,990 µs. A fourth high reading qualifies. Under the [example profile](profiles/local.host), the latest first qualifying handoff is 3,115 µs after the first observed high. The compiler rejects [one microsecond less](https://ox24.github.io/clockwing/lab.html?task=settle&budget=3114). The response claim requires consecutive successful scans and a sustained sampled input.

```sh
cargo run -- check timed/settle.cw profiles/local.host
cargo run -- prove timed/settle.cw
cargo run -- run timed/settle.cw profiles/local.host timed/settle.trace
cargo run -- verify timed/settle.cw profiles/local.host
cargo run -- route timed/warm.route --verify
cargo run -- route timed/warm.route --replay timed/warm-source.trace
```

The [technical note](output/pdf/clockwing-timer.pdf) derives the exact response bound and its inverse. The [timer guide](docs/clock.md) connects the finite counter, runtime clock checks, [Lean proof](proofs/Timer.lean) and weighted input histories. The [two-rate example](timed/warm.route) accepts every other sender generation. Losing a selected generation clears the receiver's timer. The [experiment](research/results/timers.json) tests 14,641 observation schedules and includes deliberately late and malformed scans.

## Download and check a WebAssembly controller

[Run a compiled controller](https://ox24.github.io/clockwing/lab.html?task=diverter#paths), compare it to a local file and download `Delivery.lean`. The [direct backend proof](docs/refinement.md) connects a checked register program to the actual bytes in a small WebAssembly model. It covers every finite sequence of calls, including a new input arriving before the previous scan publishes.

For Diverter, adding independent structural bounds gives 174 counted opcodes. Only **167** can occur in a matching preparation and finish, and a checked example reaches that limit. The declared byte transfers bring it to **215**. Copying both full images costs **2,471**. [Try a price that misses publication by 67 ns](https://ox24.github.io/clockwing/lab.html?task=diverter&price=101#paths) or [read the study](output/pdf/clockwing-refinement.pdf).

```sh
cargo run -- wasm examples/diverter.cw profiles/pac.host direct.wasm
node tools/inspect_wasm.mjs direct.wasm
node tools/inspect_wasm.mjs direct.wasm --lean > Module.lean
node tools/inspect_wasm.mjs direct.wasm --check Module.lean
cargo run -- refine examples/diverter.cw profiles/pac.host direct.wasm
cargo run -- price examples/diverter.cw profiles/pac.host 3 2 8000 3300 100
cargo run -- price examples/diverter.cw profiles/pac.host 3 2 8000 3300 --verify
```

See [how to run the module](docs/wasm.md). The structural inspector checks the shape and counts. `refine` and `price --verify` use Lean 4.19.0 and Z3 4.15.3. The second price command proves a threshold for every integer price given the selected overheads. The file proof covers this restricted semantics. Source interpretation, engine behavior, true clocks and physical costs still need evidence.

### Does the binary compute the right values?

The [translation validator](validation/README.md) checks a direct Wasm file against the controller words in a separately generated and checked `Timing.lean`. It compares all 128 output bytes, retained state, fault priority and possible traps over symbolic inputs. The [five scan examples](research/results/validation.json), [three route controllers](research/results/route-validation.json), [two clocked tasks](research/results/timed-validation.json) and [Rank](research/results/rank-validation.json) passed. The validator also caught 20 single-byte changes that left the path counts unchanged. One lowered the diverter deadline by just 1 µs.

## Why deadlines alone miss errors

The diverter runs every 1,000 µs. Its assumed response bound is 74 µs, leaving 106 µs before its deadline. At a phase of 100 µs a late sensor message can still be in flight. At 300 µs the axis sample can already be too old by publication. Between **115 and 291 µs** both conditions hold for every modeled event time with ±15 µs clock error. The best phase for tolerating clock error is 203 µs.

```sh
cargo run -- check examples/diverter.cw profiles/pac.host
cargo run -- run examples/diverter.cw profiles/pac.host traces/diverter.trace
cargo run -- bus examples/diverter.cw profiles/pac.host traces/diverter.bus
cargo run -- schedule examples/level.cw profiles/local.host examples/diverter.cw profiles/pac.host examples/thermal.cw profiles/slow.host
```

The [simulation](examples/line.rs) maps packed bits from two producers, checks generation and age, and packs a command byte. The [Bus tab](https://ox24.github.io/clockwing/lab.html?task=diverter&file=bus) replays a [capture](docs/captures.md) with a restart, stale session, repeated counter, missing data and a truncated frame. Change the second axis payload from `0001` to `0011` to see the blocked bit prevent a diversion.

The distributed model assumes periodic sources, a single latest-value mailbox per source, bounded relative clock error and a designated generation. For independent local tasks, `schedule` checks all periodic reservations on a common lane.

To find a start time around existing tasks, use `place`. Only the first task can move. This example reserves two neighbouring slots. The earliest start is 208 µs and the timing ceiling drops from 70 to 41 instructions.

```sh
cargo run -- place examples/diverter.cw profiles/pac.host examples/thermal.cw profiles/thermal-slot.host examples/level.cw profiles/level-slot.host
```

## Different rates and stored samples

A [three-node route](networks/cooling.route) connects a 500 µs probe, a 750 µs filter and a 1 ms fan controller. At handoff the current sample can be **922 µs** old. The filter averages two readings. The previous one can be **1,922 µs** old. Use `fresh` for the current reading and a separate `history` budget for the values carried through state.

```sh
cargo run -- route networks/cooling.route
cargo run -- route networks/cooling.route --replay networks/temperatures.trace
cargo run -- route networks/cooling.route --verify
```

The last command checks the three tasks and a proof over all integer releases. [Move both phases and drop a packet](https://ox24.github.io/clockwing/route.html) in the browser or read [the model and limits](docs/routes.md). An independent event calendar agreed with the CLI on all 750,000 phase pairs under each of two history limits. The four-page [technical note](output/pdf/clockwing-routes.pdf) derives a formula for any history limit in this example. [Lean checks the exact counts](proofs/Cooling.lean) of 41,214 and 5,166.

## If the controller stops

Software fallback works only while the host can execute it. The [clocked output guard](docs/guard.md) has its own output register. Submit the diverter result at tick 64 and it waits until tick 74. At tick 65 the same result is late. If the task disappears after a valid offer and the next snapshot is healthy, fallback follows **1,010 to 1,073 µs** after that offer.

```sh
cargo run -- guard examples/diverter.cw profiles/pac.host
cargo run -- guard examples/diverter.cw profiles/pac.host --replay traces/diverter.guard
cargo run -- guard examples/diverter.cw profiles/pac.host --limits 1073 1419
cargo run -- guard examples/diverter.cw profiles/pac.host --verify
```

[Move the delivery time](https://ox24.github.io/clockwing/#guard), [try tighter limits](https://ox24.github.io/clockwing/lab.html?task=diverter&limits=check) or [edit the trace](https://ox24.github.io/clockwing/lab.html?task=diverter&file=guard). The last command checks the scan and the abstract guard contract. The compiler also emits Verilog. Separate [circuit checks](validation/README.md#checking-the-output-guard) compared all stored bits at 154,272 simulated edges and found differences in all 22 altered designs. The [guard note](output/pdf/clockwing-guard.pdf) explains why freshness at handoff differs from age while a command remains visible. The guard needs its own working clock, sampler and output path.

## Can this desktop meet the example assumptions?

The [Windows observations](research/results/desktop/observations.json) contradict them. The 20 µs wake-up allowance failed on 14,934 of 15,000 releases. Use the first command below to see a failing audit. It exits with a nonzero status. The second runs a new local experiment for about 15 seconds without changing thread priority.

```sh
cargo run -- audit examples/diverter.cw profiles/pac.host research/results/desktop/run3.csv
python research/probe.py
```

## Check the proofs

With Lean and Z3 on PATH, `cargo run -- verify examples/diverter.cw profiles/pac.host` runs the admission, solver, scan and timing checks together. The finite explorer is separate. To inspect individual files, generate them first.

```sh
cargo run -q -- lean examples/diverter.cw profiles/pac.host > Timing.lean
lean Timing.lean
cargo run -q -- vc examples/limit.cw > Scan.lean
lean Scan.lean
cargo run -q -- smt examples/limit.cw > scan.smt2
z3 scan.smt2
```

Use UTF-8 redirection, for example Bash or PowerShell 7. Lean 4.19 checks the [timing lemmas](proofs/Rules.lean), concrete bounds and generated functional propositions. Z3 should report `sat` then `unsat`. The register-level check trusts source translation. Use [`attest` or the fixed reviewer](docs/origin.md) for a claim tied to the source files and direct WebAssembly. Semantics, runtime, native kernel and machine code, and target bounds remain separate review obligations. [See the precise scope and failure cases](docs/verification.md) and [compare the controller image with Lean](docs/object.md).

## Build and reproduce

```sh
rustup target add wasm32-unknown-unknown
lake build
python tools/build.py --verify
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

The full build uses Python 3.11+, Node 20+, Lean and Z3. It emits native and Wasm targets, replays 60,000 scans against an independent oracle and checks generated proofs. To reproduce the [count experiment](research/results/paths.json), install the [validation dependencies](validation/README.md) and run `python research/paths.py --check`. Both Wasm backends also passed the [same corpus under Wasmtime](research/README.md#second-engine-check). Open `dist/offline/index.html` to try the workbench without a server. For a compile-only bare-metal ARM check, install `rustup target add thumbv7em-none-eabihf` and add `--arm` to the build command. Follow the [C, EtherCAT and ARM checks](docs/domain.md#c-and-ethercat-experiments) to run the compiled adapters. The [research log](research/README.md#device-latches-and-lost-writes-in-version-060) covers the 16,777,216 detector and loss pairs.

For a distributable compiler, use `python tools/toolchain.py --windows` with the Windows MSVC toolchain, or `python tools/toolchain.py --linux` with the x86-64 musl target and Rust's `rust-lld` linker. The build [remaps source paths](https://doc.rust-lang.org/rustc/remap-source-paths.html) for every local crate. The browser build checks the raw module before encoding and the offline package verifies the embedded copy. Run `python tools/test_toolchain.py` for the path and stale-file controls.

The timing study independently checks 7,680 synthetic configurations by enumerating 4.8 million phases. Moving the phase admits 1,401 additional configurations on this grid. [Reproduction and limitations](research/README.md) · [Paper and figures](paper/README.md) · [Design decisions](docs/design.md) · [Rattle, AnTT and Lean](docs/rattle.md) · [Brand files](brand)

![A swallow reaches a timing edge over a factory riverbank.](brand/swallow.png)

Independent research by Timur Tasci. AI assistance and experimental limits are described in the research record.
