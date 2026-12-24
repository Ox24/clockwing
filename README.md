<picture>
  <source media="(prefers-color-scheme: dark)" srcset="brand/banner-dark.svg">
  <img alt="Clockwing" src="brand/banner.svg" width="100%">
</picture>

# Clockwing

**Write a periodic task. Check how long it may take and how old its inputs may be when the output arrives.**

Clockwing is a small synchronous language with a Rust compiler, a fixed-memory scan kernel and executable contracts. Use it for signal processing, periodic control or a group of controllers that exchange process images. Compile to a standalone Rust module or download an import-free WebAssembly controller directly from the browser. Check functional obligations with a finite explorer, Lean or Z3.

[Try it in your browser](https://ox24.github.io/clockwing/) · [Drop a device write](https://ox24.github.io/clockwing/domain.html) · [Time a delay](https://ox24.github.io/clockwing/timer.html) · [Follow a sample across controllers](https://ox24.github.io/clockwing/route.html) · [Get the release](https://github.com/Ox24/clockwing/releases/latest) · [Read the preprint](https://ox24.github.io/clockwing/clockwing.pdf) · [Language guide](docs/language.md) · [Verification](docs/verification.md) · [PAC integration](docs/hosts.md)

> Research preview for offline experiments. The example profiles use hypothetical costs. A successful check depends on the specified target and environment bounds. Keep this prototype off live machinery.

## First scan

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

Use UTF-8 redirection, for example Bash or PowerShell 7. Lean 4.19 checks the [timing lemmas](proofs/Rules.lean), concrete bounds and generated functional propositions. Z3 should report `sat` then `unsat`. The source front end, verification model, native kernel and machine code, runtime and target bounds remain trusted. The separate `refine` command also checks the direct WebAssembly file. [See the precise scope and failure cases](docs/verification.md) and [compare the controller image with Lean](docs/object.md).

## Build and reproduce

```sh
rustup target add wasm32-unknown-unknown
lake build
python tools/build.py --verify
python tools/check_delivery.py --full
python tools/check_tracking.py
python tools/adversarial.py
python research/study.py
python research/audit.py
python research/routes.py --check
node tools/test_route.cjs
node tools/test_timer.cjs
node tools/test_latches.cjs
python tools/site.py
```

The full build uses Python 3.10+, Node 20+, Lean and Z3. It emits native and Wasm targets, replays 60,000 scans against an independent oracle and checks generated proofs. To reproduce the [count experiment](research/results/paths.json), install the [validation dependencies](validation/README.md) and run `python research/paths.py --check`. Both Wasm backends also passed the [same corpus under Wasmtime](research/README.md#second-engine-check). Open `dist/offline/index.html` to try the workbench without a server. For a compile-only bare-metal ARM check, install `rustup target add thumbv7em-none-eabihf` and add `--arm` to the build command. Follow the [C, EtherCAT and ARM checks](docs/domain.md#c-and-ethercat-experiments) to run the compiled adapters. The [research log](research/README.md#device-latches-and-lost-writes-in-version-060) covers the 16,777,216 detector and loss pairs.

For a distributable compiler, use `python tools/toolchain.py --windows` with the Windows MSVC toolchain, or `python tools/toolchain.py --linux` with the x86-64 musl target and Rust's `rust-lld` linker. The build [remaps source paths](https://doc.rust-lang.org/rustc/remap-source-paths.html) for every local crate. The browser build checks the raw module before encoding and the offline package verifies the embedded copy. Run `python tools/test_toolchain.py` for the path and stale-file controls.

The timing study independently checks 7,680 synthetic configurations by enumerating 4.8 million phases. Moving the phase admits 1,401 additional configurations on this grid. [Reproduction and limitations](research/README.md) · [Paper and figures](paper/README.md) · [Design decisions](docs/design.md) · [Rattle, AnTT and Lean](docs/rattle.md) · [Brand files](brand)

![A swallow reaches a timing edge over a factory riverbank.](brand/swallow.png)

Independent research by Timur Tasci. AI assistance and experimental limits are described in the research record.
