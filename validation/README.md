# Does the binary actually compute the right value?

A one-byte edit changes the diverter's deadline from 180 to 179 µs. Its published CWV1 table still says 180. Its signatures, size, control paths and maximum operation counts stay identical. When 170 µs have elapsed and 10 µs remain reserved, the correct controller can commit. The changed one takes the late fault. The validator finds this boundary, and a [test](test_validation.py) replays the solver's witness under Wasmtime.

This is **translation validation**. Check a particular compilation against an independently interpreted register list. The approach follows the idea in [Translation Validation for Synchronous Languages](https://cs.nyu.edu/home/people/in_memoriam/pnueli/transval-icalp98.html). [Alive2](https://doi.org/10.1145/3453483.3454030) is a related application to LLVM. Clockwing's direct target has no loops or calls. Validation needs no loop unrolling.

## Reproduce the checks

For a kit containing this supplement, install the two Python dependencies below and run `python validation/check.py --compare research/results/validation.json` from the extracted directory. With no `dist/` directory, this uses the bundled references. After a full build it reads `dist/`. The `--kit` comparison always requires a separate build. A kit also contains the sources for the full experiments and negative controls.

Use the current repository. Run the [full build](../README.md#build-and-reproduce) with `--verify` first. Install the two Python dependencies in a virtual environment. From the project root run

```sh
python -m pip install --only-binary=:all: z3-solver==4.15.3.0 wasmtime==51.0.0
lean proofs/Trace.lean
python validation/check.py dist/diverter/direct.wasm dist/diverter/Timing.lean
python validation/check.py --compare research/results/validation.json
python validation/check.py --network --compare research/results/route-validation.json
python validation/test_validation.py
```

To check the [published offline ZIP](https://github.com/Ox24/clockwing/releases/download/v0.1.0/clockwing-0.1.0-offline.zip), place it in the current directory and run

```sh
python validation/check.py --kit clockwing-0.1.0-offline.zip --compare research/results/validation.json
```

The comparison uses local, freshly generated references and reads only the five direct modules from the ZIP. Their byte hashes and the independent CWV1 references must match the [archive](../research/results/validation.json). Each example admits an initial scan. Z3 reports `unsat` for all ten counterexample queries per example. This supplement checks the actual 0.1.0 modules. The 0.1.0 release predates the validator. Version 0.2.0 ships the validator and three additional [route controllers](../research/results/route-validation.json). Add `--network` and use `research/results/route-validation.json` for the route comparison.

## Check a new task

Generate the reference on a trusted development host. Use the same reviewed task and profile for the solver, Lean and module checks. The validator treats the numerical `objectWords` declaration in `Timing.lean` as its reference. It does not evaluate that file or execute the supplied module. Comparing two untrusted files that have been changed together establishes little.

```sh
cargo run -q -- verify examples/diverter.cw profiles/pac.host
cargo run -q -- lean examples/diverter.cw profiles/pac.host > Timing.lean
lean Timing.lean
cargo run -q -- wasm examples/diverter.cw profiles/pac.host direct.wasm
python validation/check.py direct.wasm Timing.lean
```

Use UTF-8 redirection, for example Bash or PowerShell 7. A browser-generated controller can replace `direct.wasm`. Keep the [Lean path and byte check](../docs/wasm.md) as well. A different profile that produces identical target words may have different host assumptions. Preserve the full build inputs.

## What the validator checks

1. [Decode the reference](reference.py). Extract the list from `Timing.lean`. Check the header, word counts, register references, field extents, seed ranges, storage overlap and state writers. Derive initial memory, fallback, old state and the expected instruction table. The separate `Instance.image_matches` theorem checks how the reference words encode the logical instructions.
2. [Read the finished binary](wasm.py). Wasmtime validates WebAssembly typing and structure. Require the exact closed ABI, five exports, one private fixed page, one active data segment and the supported opcodes. Compare the entire initial segment against the reference. The remaining bytes start at zero. Scan addresses must resolve statically below byte 528, where the read-only table starts.
3. **Compute both results symbolically.** The binary model interprets operand stacks, locals, [instruction semantics](https://webassembly.github.io/spec/core/exec/instructions.html), little-endian memory and early returns. The reference model walks CWV1 records directly. It computes the first fault, stages writes, checks elapsed time and age with 34-bit arithmetic, then commits or resets. The binary uses 64-bit time. Both models use [fixed-size bit vectors](https://smt-lib.org/theories-FixedSizeBitVectors.shtml). They handle division by zero and signed overflow explicitly.
4. [Search for differences](check.py). Validate one successful reference scan exists at initialization under zero time before handoff. Then ask whether any admitted prestate and any raw inputs can distinguish the two transitions. Each query has a 30-second limit. A difference, trap, unsupported encoding, timeout or unknown result prevents acceptance. A reported witness prints unsigned bit patterns. A witness may contain an in-range state unreachable from initialization.

| Query | Difference that would refute the claim |
|---|---|
| `put`, `get`, `word` | Wrong return value, memory trap, unexpected write to any byte or failure to write the intended byte, for arbitrary arguments and prior memory |
| `refuse_begin`, `refuse_finish` | Repeating a pending begin or finishing an idle scan can trap, return anything except −1 or modify any memory |
| `prepare` | A fresh begin can trap, return a nonzero code, fail to mark pending or alter the inputs, committed outputs or retained state |
| `status` | Finish can trap, report the wrong fault, leave the pending flag set or modify replacement input |
| `published_image` | Any one of 128 output bytes differs from the accepted result or the complete fallback |
| `retained_state` | Any of 64 retained bytes differs from the staged state or the reset value |
| `range_preservation` | An accepted source transition can move an output or a state value outside its declared interval |

Initial active state values range independently over their declared intervals. Previous assigned output bytes and scratch memory are arbitrary. Unused output and retained bytes start at zero and the comparison includes them. Input and metadata cover every bit pattern, including invalid data, counter discrepancies, backwards time and extreme elapsed values. Replacing the complete input between begin and finish is allowed.

## From one transition to a history

The [Lean theorem](../proofs/Trace.lean) `ClockwingTrace.history` states a conditional forward simulation for any finite host call sequence. Its reference saves the input and timestamp until finish. A guest may instead save intermediate results. A pending guest must be able to complete correctly for every replacement input and elapsed time. This condition survives any number of byte writes, reads and rejected calls. Induction then covers every prefix, including one ending during a transaction.

The theorem assumes corresponding initial states, an immutable table, exact accessor and invalid-order behavior and a correct transaction for each permitted state. **Lean does not consume Z3 results.** The correspondence between these hypotheses, the Python models and the actual WebAssembly specification remains a review obligation. No solver verdict is added to Lean as an axiom.

The [file proof](../docs/refinement.md) discharges these hypotheses separately for the direct backend. After the build run `lake build`, `python tools/check_delivery.py --full` and `python research/paths.py --check`. The last experiment also checks symbolic instruction charges and exercises the files in V8 and Wasmtime. Its [results](../research/results/paths.json) include one deliberate violation of the state invariant. For the Level controller a corrupted state of 2,000 permits a longer preparation, while the actual initializer and valid host calls rule it out.

## Controls and limitations

[Thirteen one-byte substitutions](test_validation.py) leave the full structural inspector report unchanged and all fail the semantic comparison. A separate local-index edit introduces a divide-by-zero trap in the filter. Other controls cover an unsupported loop, a changed table, a changed reference, an impossible initial scan, signed arithmetic, unaligned I/O, two retained cells and the 256-slot limit.

This checks the direct backend only. Trust still includes the front end, intended reference, Python decoders, symbolic interpreters, solver, validator, engine, compiler and physical host. The models share the word format and arithmetic conventions. An error common to both can escape. An equivalent program can be rejected for leaving the restricted subset. An accepted module can still run late, read the wrong wire, or request an inappropriate fallback. Use the [target assumptions](../docs/verification.md) and [host checks](../docs/hosts.md) separately.

## Checking the output guard

The independent [output guard](../docs/guard.md) is a synchronous circuit distinct from the direct Wasm controller. These checks cover **generated Clockwing circuits only**. Build with `python tools/build.py --verify` first, or use `--kit` for a comparison in an unpacked release. Install the following into a **separate Python virtual environment**. The pinned YoWASP runtime needs an earlier Wasmtime than the direct Wasm checker.

```sh
python -m pip install --only-binary=:all: z3-solver==4.15.3.0 yowasp-yosys==0.72.0.0.post1310 yowasp-runtime==1.96 wasmtime==47.0.1
lean proofs/Guard.lean
python validation/guard.py dist/diverter/guard.v dist/diverter/Timing.lean
python validation/guard.py --compare research/results/guards.json
python validation/test_guard.py
python validation/guard_sim.py --compare research/results/guard-sim.json
python research/guards.py --check
```

Activate that environment so that `yowasp-yosys` is on PATH. The CI job sets `YOWASP_MOUNT=/=.` to expose the temporary work directory to the WebAssembly tool. The simulator also needs a C++17 compiler (default `g++`, set `CXX` to change it) and the release Rust toolchain. The negative tests require the built controllers and Lean. The final experiment needs the release CLI and the Python Z3 package.

For a kit without a build, use `python validation/guard.py --kit --compare research/results/guards.json`. A Windows or Linux executable kit also supports `python research/guards.py --kit --check`. Verify the bundled checksums and generate a clean reference in a separate checkout if you need independence from the distributor.

### Which evidence comes from where?

- [Guard.lean](../proofs/Guard.lean) works over events classified as silence, fault or valid send. The compiler specializes it to the task. `guard --verify` checks the functional and timing proofs and this mathematical contract. It does not invoke Yosys.
- [guard.py](guard.py) reads the [Yosys SMT transition relation](https://yosyshq.readthedocs.io/projects/yosys/en/stable/cmd/index_backends.html#write-smt2-write-design-to-smt-libv2-file) and checks the circuit structure. All sequential bits must use one rising edge. No other state or inferred RAM is allowed. A whitelist restricts combinational cells. The reference comes from separately checked CWV1 words and the response theorem in `Timing.lean`. The reference extends the release age before adding the response, while the implementation compares against a precomputed threshold.
- The full transition query leaves all prior registers, inputs and simultaneous events free. A satisfying assignment identifies differing next registers. Require `unsat` for this query. The [archive](../research/results/guards.json) includes a hash of each Verilog file. Five additional queries must be `sat` to witness possible reset, arm, last legal offer, normal publication and missing result. A witness describes one edge in the invariant region. Reachability from reset is a separate question.
- Nine more counterexample queries use the circuit directly. The first two check invariant establishment on reset and preservation on every non-reset edge. The region bounds the tick and diagnostic, requires typed visible data, an active session when armed, a fallback when disarmed, consistent pulses and a pending image only up to the handoff. The next seven check the origin of saved data, the abstract event window, publication, missing results, holding the prior command, rearm and health. All must return `unsat`. Unknown, unsupported structures and timeouts fail the check.
- [test_guard.py](test_guard.py) changes 21 aspects of the diverter and one signed comparison in the limiter. Every modified circuit must produce a mismatched transition. Nine of those mutations are also tested with the full reference comparison disabled, one per circuit property. Separate controls change the clock polarity, pair a circuit with the wrong timing file or tighten four Lean claims beyond what the model permits.
- [guard_sim.py](guard_sim.py) generates a [CXXRTL](https://yosyshq.readthedocs.io/projects/yosys/en/stable/cmd/index_backends.html#write-cxxrtl-convert-design-to-c-rtl-simulation) model, compiles [a C++ comparison driver](guard_runner.cc) and applies the [Rust vectors](../examples/guard_vectors.rs) as actual low-to-high transitions in the simulator. Every visible and internal register participates. The [record](../research/results/guard-sim.json) stores edge counts and hashes of the vectors.

The solver sees the synchronous two-valued relation supplied by Yosys. It assumes well-defined binary inputs and a functioning clock. The Python and Lean models correspond by review. There is no proof import from the solver into Lean or proof of the hardware toolchain. Both circuit paths depend on Yosys. The tests make no claim about silicon, metastability, wiring or application safety.

## Checking clocked tasks

After a verified build, use the Wasmtime 51 and Z3 environment for the first group. Use the separate circuit toolchain for the second.

```sh
python validation/check.py --timed --compare research/results/timed-validation.json
python validation/test_validation.py
python research/timers.py --check
node tools/test_timer.cjs
```

```sh
python validation/guard.py --timed --compare research/results/timed-guards.json
python validation/guard_sim.py --timed --compare research/results/timed-guard-sim.json
```

The symbolic decoder reads the unsigned work budget, the profile jitter and the source jitter from slot zero. It checks that all three fit their declared timing domains. It reserves both private job cells, compares successors at 33 bits and checks rollback, including a failure between staging and handoff. Seven clocked executable mutations leave the CWV1 table and operation counts unchanged. They change the jitter or work limit, wrap detection, the continuity flag, its reset, the duration comparison or the saved first offset. The jitter counterexample is replayed with Wasmtime.

An unpacked kit can use `python validation/check.py --timed --compare research/results/timed-validation.json` with the bundled references. To validate a downloaded ZIP against a separate checkout, use `--timed --kit PATH.zip` in that checkout. To validate its RTL from an unpacked kit, use `python validation/guard.py --timed --kit --compare research/results/timed-guards.json`.

## A diagnostic output at the device

Build the examples with `python tools/build.py --verify`. Use the [ordinary validation environment](#reproduce-the-checks) for the first two commands and the [separate logic environment](#checking-the-output-guard) for the last two.

```sh
python validation/check.py dist/devices/rank/direct.wasm dist/devices/rank/Timing.lean --compare research/results/rank-validation.json
python research/paths.py --devices --check
python validation/guard.py dist/devices/rank/guard.v dist/devices/rank/Timing.lean --compare research/results/rank-guard.json
python validation/guard_sim.py --devices --compare research/results/rank-guard-sim.json
```

The 66-instruction Rank program has an accepting initial case and ten unsatisfiable transaction counterexample queries. The [independent guard trace](../research/results/rank-guard-sim.json) includes a further 26,917 simulated edges and 26 publications. The [application proof](../docs/domain.md#from-a-guest-file-to-five-physical-bits) additionally checks the intended logical and physical decoder. These are distinct checks. A swapped but structurally valid mapping demonstrates why a separate specification is useful.
