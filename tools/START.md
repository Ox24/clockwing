# Clockwing 0.8.10

## Caution · Research preview

Clockwing is a research preview for isolated tests with simulated I/O. Do not connect it to live machinery or use it for production or safety-critical control. A proof applies only to its stated model and assumptions. It does not certify a physical system.

Review the tools, examples and generated code before running them. You run them at your own risk. To the extent permitted by applicable law, the authors and contributors provide Clockwing without warranty and accept no liability for loss or damage arising from its use, including code execution. Mandatory rights and liabilities remain unaffected.

## Getting started

Extract the archive. Open [Clockwing](workbench/index.html) for a first example or [the editor](workbench/editor.html?example=maximum) to write a program. The editor compiles locally, executes a fixed-memory WebAssembly guest and compares the output with the reference implementation. The examples work offline without a real-time kernel. Links to GitHub need a connection.

[Language guide](docs/functions.md) · [Grammar](docs/syntax.md) · [Paper](workbench/clockwing-language.pdf) · [Verification](docs/verification.md) · [VS Code support](editors/README.md) · [Roadmap](workbench/roadmap.html)

### Try a change

1. Run `maximum([8, -3, 5, 2])` and the all-negative call. Then change `var best = xs[0];` to `var best = 0;`. The test on the negative array fails. Restore the original code.
2. Delete the `ensures` clause containing `any`. Check the alternative result `9` for the first call. Both `8` and `9` meet the remaining clause. Restore the clause to require a result that occurs in the array.
3. Keep the implementation and both clauses. Set the deadline to `94us`, then `93us`. The first is accepted. The second fails admission. The bound assumes the hypothetical prices in `profiles/local.host`. It is not a measurement of this computer.

### Trace a typed accumulator

Open [Decimal digits](workbench/editor.html?example=decimal&panel=trace) to follow four updates. The initial value is 0. The digits 1, 0, 9 and 3 produce 1093. The independent contract checks that value using place weights.

```sh
clockwing trace projects/fold/decimal.cw 'decimal([1,0,9,3])'
clockwing test projects/fold/cheapest.cw projects/fold/cheapest.cwt
clockwing check projects/fold/advance.cw profiles/local.host
```

The [fold guide](docs/folds.md) explains empty prefixes, tie handling and the cost of the longest range. Run `python tools/test_folds.py --kit --full` for the application proofs and binary checks.

### Process an interrupted stream

Open [Restarting a stateful call](workbench/recovery.html) and try the value 3 with and without a first marker. The unmarked byte completes the earlier integer as 65,535. The marked byte starts and finishes a new value. The archive download contains source, inputs, runtime results and commands you can replay in an isolated directory.

```sh
clockwing test projects/decoder/decode.cw projects/decoder/decode.cwt
clockwing verify programs/varint.cw --with projects/decoder/decode.cw
python tools/test_recovery.py --kit --full
```

The final command checks the [application proofs](docs/recovery.md) and four WebAssembly programs. Run it from the kit root after installing the proof tools.

### Verify two projects together

Open [Proof reuse across projects](workbench/proofs.html) to compare a color encoder and a wrapping counter. A shared module can supply four proofs in one Lean session. Add a check to the decoder and inspect how its cost affects the counter deadline. The [verification guide](docs/reuse.md) explains how to reproduce the proofs.

### Run the compiler

In a Windows kit replace `./clockwing` with `.\clockwing.exe` in PowerShell. Use these commands at the root of an extracted native kit.

```sh
./clockwing eval programs/transpose.cw 'transpose[2]([[1, 2], [3, 4]])'
./clockwing check programs/transpose.cw profiles/local.host
./clockwing contract programs/edit.cw --case '1,2,3,2,3,1'
./clockwing inspect programs/center.cw
./clockwing eval programs/center.cw 'center[3]([2,-7,0])'
./clockwing fmt programs/maximum.cw --check
./clockwing eval programs/maximum.cw 'maximum([-8, -3, -5, -2])'
./clockwing test programs/search.cw programs/search.cwt
./clockwing trace programs/search.cw 'find([1,4,0,4],4)'
./clockwing explore programs/search.cw
./clockwing simulate programs/motion.cw profiles/local.host programs/motion.cwr
./clockwing test projects/mailbox/library.cwp projects/mailbox/cases.cwt
./clockwing check projects/mailbox/arrival.cwp profiles/local.host
./clockwing events events/streams.cws --simulate events/arrivals.txt
```

The search checks 32,768 inputs. The fourth motion call is late and resets both child instances. The mailbox project shows how several files can form one program. [The FIFO workbench](workbench/events.html) lets two independent sources release jobs at the same instant.

### Check a shared deadline model

Use the [mixed workbench](workbench/mixed.html) to compare a proved upper bound, an inconclusive analysis and a confirmed miss. These commands show the model, replay selected arrivals, and inspect a separate counterexample.

```sh
./clockwing mixed events/mixed.cws
./clockwing mixed events/mixed.cws --simulate events/mixed.txt
./clockwing mixed events/overload.cws --witness events/tie.txt
```

To verify the packaged evidence with Lean and Z3, run both commands below. The first proves a positive result for the specified processor. The second proves that two legal dispatches can already force a miss. **Success on the second command confirms the defect.** See the [proof assumptions and independent review](docs/mixed.md).

```sh
./clockwing mixed events/mixed.cws --check events/generated/mixed
./clockwing mixed events/overload.cws --witness events/tie.txt --check events/generated/overload
```

### Save and replay a failing test

In the [module project](workbench/editor.html?example=features&panel=functions), inspect `Peak.measure[3]`, then `Travel.measure[3]`. Select the declaration link to switch files. Both modules have a private `normalize` helper. The [walkthrough](projects/features/README.md) explains the tenth test and the independent proof.

Open the [repair exercise](workbench/editor.html?example=window). The code intentionally fails. Use **Explore inputs**, then **Add to tests**. Insert `&& bit` at the end of the expression that computes `hit`. Run the tests again. The [lesson](projects/window/README.md) shows how to verify the failure and the repair with Lean, check what the specification omits and compare two deadlines.

### Check a library from its source

From a trusted kit, run `python tools/review_library.py programs/center.cw`. The [library reviewer](docs/verification.md#review-every-function-from-source) needs Python 3.11+ and Lean 4.19.0 with Lake. It checks both functions at all four sizes, using only the supplied source and trusted proof code. For a multi-file example run `python tools/review_library.py projects/mailbox/library.cwp --json`. Use the resulting digests to identify the reviewed files.

### Verify the delivered program

The browser exports proposed proofs. To check a program, install Lean 4.19.0 and Z3 4.15.3 and use a native kit. Choose a new output directory. With Python 3.11+ and Lake, the final command also works from a trusted source-only kit using the guest in `programs/generated/maximum/direct.wasm`.

```sh
./clockwing verify programs/maximum.cw
./clockwing contract programs/maximum.cw --require-unique
./clockwing verify programs/maximum.cw profiles/local.host --emit checked-maximum
python tools/review.py programs/maximum.cw profiles/local.host checked-maximum/program.wasm
```

These checks establish different facts. The first covers all functions, the second checks whether the written contract fixes the result, and the third binds one timed entry to a particular binary. The final command runs the independent reviewer on data files. Use the fixed reviewer from a trusted source. Never execute Lean files received from an untrusted build. For a shared processor use the [event](docs/events.md) or [periodic](docs/systems.md) verification procedure.

The [external specification examples](docs/specifications.md) include matrix transposition, minimum edit distance, a first-index search, signed division and an identity over entire histories of successful calls. Run `python tools/programs.py --kit --proof` to check their Lean theorems and four counterexamples to edited functions.

## Inspect a compiler decision

Open the [pulse detector](workbench/editor.html?example=pulse&panel=ir). In **View IR**, choose **Reused values**. Follow request 39 to its call, its source and its first use. Select **Explicit checks** to see all eight assertions and the final postcondition. Remove `shared` from `power` and check the same deadline. The response bound changes from 146 µs to 194 µs under the supplied prices.

```sh
./clockwing test projects/pulse/pulse.cw projects/pulse/pulse.cwt
./clockwing ir projects/pulse/pulse.cw --slots
./clockwing verify projects/pulse/pulse.cw
./clockwing verify projects/pulse/pulse.cw profiles/local.host --emit checked-pulse
python tools/review.py projects/pulse/pulse.cw profiles/local.host checked-pulse/program.wasm
```

The [guide](docs/sharing.md) describes the equivalence proof, the mathematics of the detector and a larger program with overlapping windows.

## Verify the state across calls

Open the [state invariant exercise](workbench/invariants.html) locally. Try each variant and compare a violation that can occur on the second call with a transition whose starting state is unreachable. The downloadable test is available only in the first case.

```sh
./clockwing test projects/rolling/rolling.cw projects/rolling/rolling.cwt
./clockwing simulate projects/rolling/rolling.cw profiles/local.host projects/rolling/rolling.cwr
./clockwing verify projects/rolling/rolling.cw
./clockwing verify projects/rolling/rolling.cw profiles/local.host --emit checked-rolling
python tools/review.py projects/rolling/rolling.cw profiles/local.host checked-rolling/program.wasm
```

The timing example reaches the 126 µs deadline under the supplied assumptions. A simulated late call exercises reset. The [guide](docs/invariants.md) separates the checks of the initial values, the update and the stored state in the executable. Use a fresh directory for each export.

## Stateful programs and sample age

The [history workbench](workbench/history.html) shows how a program can use a previous byte in a current result. The first three commands run without a solver. The proof checks need Lean and Z3. The final reviewer requires Python and Lean.

```sh
./clockwing test projects/delay/delay.cw projects/delay/delay.cwt
./clockwing simulate projects/restart/restart.cw profiles/local.host projects/restart/loss.cwr
./clockwing route projects/trend/trend.route --lineage projects/trend/second.trace
./clockwing verify projects/delay/delay.cw
./clockwing route projects/trend/trend.route --check projects/trend/generated/Route.lean
python tools/review_library.py projects/delay/delay.cw
```

A [history clause](docs/history.md) bounds earlier calls. A communication route adds timing assumptions and checks the age in microseconds. The supplied loss example and late completion exercise fault handling in simulation.

## Periodic I/O and supporting tools

Open the [task workbench](workbench/lab.html) for programs using explicit port layouts. Select **Thermal** to start with a complete example. Use **Explore states** to check the output property across 332 reachable transitions. Replace `temp < 65` with `temp < 64` in the last line to produce a counterexample. Reset the program. Change `deadline 200` to `deadline 57` and click **Check bounds**. The host profile gives a response bound of 58 µs, so this deadline cannot be guaranteed. A hard deadline must hold on every release under all permitted operating conditions. The supplied host costs are hypothetical.

For an example with several inputs, select **Diverter**, run its trace, then explore its states. The output changes only after two good scans. Cycle 2 has a repeated sequence number. It resets the state and requests the fallback. Replace the last assertion with `assert !open` and explore again to see the shortest failing trace.

Open **workbench/route.html** for the three-controller experiment. Choose the tighter history limit, move both start times and try losing probe sample 12. The reference proof in `networks/generated/Route.lean` covers the unmodified schedule. The four-page [technical note](workbench/clockwing-routes.pdf) derives the exact count of phase pairs for any history budget.

For a stalled task, choose **Guard** in [Technical studies](workbench/studies.html#guard) or in the Diverter workbench. A result at tick 64 publishes at tick 74. Changing the delivery to tick 65 trips the guard. The [guard note](workbench/clockwing-guard.pdf) follows the last valid result through a later silent job.

Open **workbench/timer.html** for the sampled-time experiment. Select **Latest handoff** to find the 3,115 µs schedule. Click **Edit this trace** and inspect the rise and fall on consecutive scans. The [timer note](workbench/clockwing-timer.pdf) derives the exact response formula. The [clock guide](docs/clock.md) explains the 2 ms delay, the assumed work bound and the network receiver.

Choose **Wasm** in [Technical studies](workbench/studies.html#wasm) to run the Level filter. Change the sample age from 89 to 90 µs. The second output changes from 350 to 0 and the count rises from 167 to 168. The [WebAssembly note](workbench/clockwing-refinement.pdf) and [proof guide](docs/refinement.md) explain the acceptance rule and the timing assumptions.

Open **workbench/domain.html** and deliver the missing write on job 3. Continue to **Lost writes** to change the input or drop any of twelve messages. The two counters can produce identical command bits while revealing different losses. The [device study](workbench/clockwing-latches.pdf) and [host integration guide](docs/domain.md) describe the timing and error model.

## Check the specification

Use [the interactive comparison](workbench/core.html#contracts) to see all four combinations of command and next state at 60. In a native kit, the first two commands below need no other software. Proof commands need Z3 and Lean. The last two use a fixed source reviewer with Python, Lake and Lean.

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

In a native kit, `python tools/test_docs.py` checks the runnable documentation against the packaged compiler and evidence. In the offline kit run it after the release build above. Python 3.11 or later is required.

See [README.md](README.md) for the full build, which also needs the Rust Wasm target, Python, Node, Z3 and Lean. The included `site/` folder is build input. Use `workbench/` for the ready-to-run pages. Release packaging itself needs a Git checkout. Run checksum verification before rebuilding because some scripts regenerate the included tables.

## Optional data check

With Python 3.10+ and the pinned dependencies in `validation/README.md`, run `python validation/check.py --compare research/results/validation.json` to check the five individual direct modules. Run `python validation/check.py --network --compare research/results/route-validation.json` for the three connected ones. Use a fresh reference from a trusted source build for independent review. The two clocked tasks use `python validation/check.py --timed --compare research/results/timed-validation.json`. From an executable kit, use `python research/timers.py --kit --check` to check their traces. The mutation tests require a release build. With no `dist/` directory, the kit checks the bundled references. After a full build it uses `dist/`. The `--kit` comparison always requires separate local build outputs.

Run `python research/paths.py --kit --check` in the same validation environment with Node installed. It independently checks the ten direct binaries, runs the stock and instrumented versions on both engines and compares the results with the archived values. Add `--devices` to run the corresponding check on Rank. Use `python validation/check.py devices/generated/rank/direct.wasm devices/generated/rank/Timing.lean --compare research/results/rank-validation.json` for the symbolic transaction check.

## Optional circuit check

Use the separate environment in [the circuit instructions](validation/README.md#checking-the-output-guard). Run `python validation/guard.py --kit --compare research/results/guards.json` in any extracted kit. The two executable kits also support `python research/guards.py --kit --check` to replay all 362 final offers. Learn about the [protocol and assumptions](docs/guard.md) before interpreting the result.

## Limits

These are research tools for offline experiments. The timing and memory checks are conditional. The host, external clocks, drivers, deployment stack and physical outputs need separate validation. A timely fallback cannot be guaranteed by a stalled task. Never connect this preview to live equipment.
