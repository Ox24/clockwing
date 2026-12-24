# Clockwing 0.8.0

## Caution · Research preview

Clockwing is a research preview for isolated tests with simulated I/O. Do not connect it to live machinery or use it for production or safety-critical control. A proof applies only to its stated model and assumptions. It does not certify a physical system.

Review the tools, examples and generated code before running them. You run them at your own risk. To the extent permitted by applicable law, the authors and contributors provide Clockwing without warranty and accept no liability for loss or damage arising from its use, including code execution. Mandatory rights and liabilities remain unaffected.

## Getting started

Extract this directory first. Open **workbench/index.html** to write and verify a periodic task, or open **workbench/lab.html** to edit and run a program. The compiler runs locally. No server, network connection or special kernel is needed. The links to GitHub require a connection.

[Read the language paper](workbench/clockwing-language.pdf) · [Project workbench](workbench/project.html) · [Source and binary verification](docs/origin.md) · [Hard deadline proof](docs/systems.md)

Select **Thermal** to start with a complete example. Use **Explore states** to check the output property across 332 reachable transitions. Replace `temp < 65` with `temp < 64` in the last line to produce a counterexample. Reset the program. Change `deadline 200` to `deadline 57` and click **Check bounds**. The host profile gives a response bound of 58 µs, so this deadline cannot be guaranteed. A hard deadline must hold on every release under all permitted operating conditions. The supplied host costs are hypothetical.

For an example with several inputs, select **Diverter**, run its trace, then explore its states. The output changes only after two good scans. Cycle 2 has a repeated sequence number. It resets the state and requests the fallback. Replace the last assertion with `assert !open` and explore again to see the shortest failing trace.

Open **workbench/route.html** for the three-controller experiment. Choose the tighter history limit, move both start times and try losing probe sample 12. The reference proof in `networks/generated/Route.lean` covers the unmodified schedule. The four-page [technical note](workbench/clockwing-routes.pdf) derives the exact count of phase pairs for any history budget.

For a stalled task, choose **Guard** in [Technical studies](workbench/studies.html#guard) or in the Diverter workbench. A result at tick 64 publishes at tick 74. Changing the delivery to tick 65 trips the guard. The [guard note](workbench/clockwing-guard.pdf) follows the last valid result through a later silent job.

Open **workbench/timer.html** for the sampled-time experiment. Select **Latest handoff** to find the 3,115 µs schedule. Click **Edit this trace** and inspect the rise and fall on consecutive scans. The [timer note](workbench/clockwing-timer.pdf) derives the exact response formula. The [clock guide](docs/clock.md) explains the 2 ms delay, the assumed work bound and the network receiver.

Choose **Wasm** in [Technical studies](workbench/studies.html#wasm) to run the Level filter. Change the sample age from 89 to 90 µs. The second output changes from 350 to 0 and the count rises from 167 to 168. The [WebAssembly note](workbench/clockwing-refinement.pdf) and [proof guide](docs/refinement.md) explain the acceptance rule and the timing assumptions.

Open **workbench/domain.html** and deliver the missing write on job 3. Continue to **Lost writes** to change the input or drop any of twelve messages. The two counters can produce identical command bits while revealing different losses. The [device study](workbench/clockwing-latches.pdf) and [host integration guide](docs/domain.md) describe the timing and error model.

## Check the specification

Use [the interactive comparison](workbench/index.html#contracts) to see all four combinations of command and next state at 60. In a native kit, the first two commands below need no other software. Proof commands need Z3 and Lean. The last two use a fixed source reviewer with Python, Lake and Lean.

```sh
./clockwing contract examples/thermal.cw --case 60,0
./clockwing contract paper/examples/complete.cw --state --finite
./clockwing contract examples/thermal.cw --verify
./clockwing contract paper/examples/complete.cw --state --require-unique
python tools/review_contract.py examples/thermal.cw --case 60,0 --alternative 1,0
python tools/review_contract.py paper/examples/complete.cw --state
```

The short specification permits a different output with the same input and previous state. The four-clause specification fixes both values. See [the scope and limitations](docs/contracts.md).

## Check a program or project

The task workbench can download a verification ZIP containing the source, profile, WebAssembly and proof proposals. Extract the ZIP and use its README for the exact commands. In the project workbench, edit a block, a host profile or the shared processor manifest. Check the project and download a multi-task ZIP for Lean. Edits stay local to the tab.

In this kit, with Lean 4.19.0 and Z3 4.15.3 on your path, run

```sh
./clockwing expand blocks/merge.cw profiles/local.host --check blocks/generated/merge/Expansion.lean
./clockwing attest blocks/merge.cw profiles/local.host blocks/generated/merge/direct.wasm --check blocks/generated/merge/Origin.lean
./clockwing system systems/control.cws --check systems/generated/control
```

For an independent review with a trusted copy of this kit, Python 3.11+, Lake and Lean, run

```sh
python tools/review.py blocks/merge.cw profiles/local.host blocks/generated/merge/direct.wasm --json
python tools/review_system.py systems/control.cws systems/generated/control
```

The project proof covers every release under stated processor and host assumptions. Try `./clockwing system systems/late.cws`. The compiler must reject publication that needs 8,001 ns of guaranteed service when only 8,000 ns are available. See [the counterexample](docs/systems.md#the-fault-that-finishes-one-nanosecond-late).

## Command-line kits

The Windows and Linux kits include an executable. In PowerShell, use `.\clockwing.exe` where the following commands show `./clockwing`. Run from the extracted directory.

```sh
./clockwing --version
./clockwing check examples/thermal.cw profiles/local.host
./clockwing prove examples/thermal.cw
./clockwing domain examples/diverter.cw profiles/pac.host devices/diverter.domain
./clockwing domain examples/diverter.cw profiles/pac.host devices/diverter.domain --replay devices/loss.csv
./clockwing domain devices/rank.cw devices/rank.host devices/rank.domain --audit devices/rank.csv
./clockwing prove devices/rank.cw
./clockwing price examples/diverter.cw profiles/pac.host 3 2 8000 3300 100
./clockwing check timed/settle.cw profiles/local.host
./clockwing prove timed/settle.cw
./clockwing run timed/settle.cw profiles/local.host timed/settle.trace
./clockwing route timed/warm.route --replay timed/warm-source.trace
./clockwing route networks/cooling.route
./clockwing route networks/cooling.route --replay networks/temperatures.trace
./clockwing check examples/diverter.cw profiles/pac.host
./clockwing prove examples/diverter.cw
./clockwing run examples/diverter.cw profiles/pac.host traces/diverter.trace
./clockwing bus examples/diverter.cw profiles/pac.host traces/diverter.bus
./clockwing guard examples/diverter.cw profiles/pac.host
./clockwing guard examples/diverter.cw profiles/pac.host --replay traces/diverter.guard
./clockwing guard examples/diverter.cw profiles/pac.host --limits 1073 1419
./clockwing place examples/diverter.cw profiles/pac.host examples/thermal.cw profiles/thermal-slot.host examples/level.cw profiles/level-slot.host
```

Settle has 44 reachable application states and 968 transitions. The network receiver rejects the missing generation at job 7. The diverter commands show a 74 µs response bound, 16 transitions, a replay with several rejected scans, a capture with hexadecimal command bytes and a 41-instruction ceiling with two fixed neighbours. The device log holds job 2 through job 3 and reports a 1,420 µs age bound. Rank explores 98 states and 784 transitions. The following audit is expected to **fail**. It finds observations that contradict the sample profile.

```sh
./clockwing audit examples/diverter.cw profiles/pac.host research/results/desktop/run3.csv
```

## Recheck the evidence

All three kits include sources, example host profiles, traces and generated targets. See `generated/diverter/` for the listing, Rust and WebAssembly controllers, expected results and proof files. The clocked cases are in `timed/generated/`, including their own `Route.lean`. The diverter uses `pac.host`. The four local tasks use `local.host`.

Install Lean 4.19.0 and Z3 4.15.3 separately to check the proofs. Use Node 20+ to compare the direct module with its certificate. No local solver is required to run the finite explorer. From any kit run the first seven commands. The CLI kits also support the last five commands to regenerate and check scan and timing obligations from source.

```sh
lean generated/diverter/Scan.lean
lean generated/diverter/Timing.lean
lean generated/diverter/Guard.lean
lean networks/generated/Route.lean
lean proofs/Cooling.lean
z3 generated/diverter/scan.smt2
node tools/inspect_wasm.mjs generated/diverter/direct.wasm --check generated/diverter/Module.lean
./clockwing verify examples/diverter.cw profiles/pac.host
./clockwing route networks/cooling.route --verify
./clockwing guard examples/diverter.cw profiles/pac.host --verify
./clockwing refine examples/diverter.cw profiles/pac.host generated/diverter/direct.wasm --check generated/diverter/Delivery.lean
./clockwing price examples/diverter.cw profiles/pac.host 3 2 8000 3300 --check generated/diverter/Quote.lean
```

Expect Lean to list the theorems and their logical dependencies. Z3 should report `sat` then `unsat`. See `docs/verification.md` and `docs/object.md`. The source revision is recorded in `SOURCE.txt`. The source, scripts, research tables and figure generators are included. The [first paper](workbench/clockwing.pdf) covers the single-consumer timing study. All seven manuscripts have BibTeX entries in `workbench/`.

## Device certificates

The four adapters live in `devices/generated/`. The first command checks the three-bit diagnostic controller, the embedded WebAssembly bytes, all five output bit positions and the maximal number of attainable register histories in the timing model. The second checks the diverter mapping and latch contract. Both work in all kits. The remaining commands need a CLI kit. The last one regenerates the first certificate.

```sh
lean --tstack=65536 devices/generated/rank/Tracking.lean
lean devices/generated/diverter/Device.lean
./clockwing domain examples/diverter.cw profiles/pac.host devices/diverter.domain --verify
python tools/tracking.py --kit
```

With Rust, a C11 compiler and Python installed, run `python tools/devices.py --kit` and `python research/latches.py --kit --check` in a CLI kit. The [ARM instructions](docs/domain.md#arm-experiment) describe the emulator and cross target. All clocks and all device observations in these examples are synthetic.

## Rebuild without a connection

With Rust 1.90 and its native toolchain already installed, you can build and test in a copy of the extracted kit. The compiler and scan kernel have no external crate dependencies.

```sh
cargo test --workspace --locked --offline
cargo build --release --locked --offline --bin clockwing
```

See [README.md](README.md) for the full build, which also needs the Rust Wasm target, Python, Node, Z3 and Lean. The included `site/` folder is build input. Use `workbench/` for the ready-to-run pages. Release packaging itself needs a Git checkout. Run checksum verification before rebuilding because some scripts regenerate the included tables.

## Optional data check

With Python 3.10+ and the pinned dependencies in `validation/README.md`, run `python validation/check.py --compare research/results/validation.json` to check the five individual direct modules. Run `python validation/check.py --network --compare research/results/route-validation.json` for the three connected ones. Use a fresh reference from a trusted source build for independent review. The two clocked tasks use `python validation/check.py --timed --compare research/results/timed-validation.json`. From an executable kit, use `python research/timers.py --kit --check` to check their traces. The mutation tests require a release build. With no `dist/` directory, the kit checks the bundled references. After a full build it uses `dist/`. The `--kit` comparison always requires separate local build outputs.

Run `python research/paths.py --kit --check` in the same validation environment with Node installed. It independently checks the ten direct binaries, runs the stock and instrumented versions on both engines and compares the results with the archived values. Add `--devices` to run the corresponding check on Rank. Use `python validation/check.py devices/generated/rank/direct.wasm devices/generated/rank/Timing.lean --compare research/results/rank-validation.json` for the symbolic transaction check.

## Optional circuit check

Use the separate environment in [the circuit instructions](validation/README.md#checking-the-output-guard). Run `python validation/guard.py --kit --compare research/results/guards.json` in any extracted kit. The two executable kits also support `python research/guards.py --kit --check` to replay all 362 final offers. Learn about the [protocol and assumptions](docs/guard.md) before interpreting the result.

## Limits

These are research tools for offline experiments. The timing and memory checks are conditional. The host, external clocks, drivers, deployment stack and physical outputs need separate validation. A timely fallback cannot be guaranteed by a stalled task. Never connect this preview to live equipment.
