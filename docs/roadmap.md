# Clockwing development roadmap

[Public roadmap](https://ox24.github.io/clockwing/roadmap.html) · [Current release](https://github.com/Ox24/clockwing/releases/tag/v0.8.3) · [Release history](https://github.com/Ox24/clockwing/releases) · [Builds](https://github.com/Ox24/clockwing/actions)

Clockwing 0.8.3 is a research preview. Use simulated I/O in an isolated environment. The [execution notice](https://ox24.github.io/clockwing/#caution) applies to the tools, examples and generated programs.

This file tracks decisions and acceptance tests. The release tag records what shipped. Targets may move when a design changes or a proof fails.

## Released in 0.8.3

| Area | What you can do | Evidence and limits |
|---|---|---|
| Programs | Write and call typed functions, construct arrays with `map` and use local variables, records, optional values and enums with data. Split a program into [modules](functions.md#publish-a-module) with explicit exports. | [Programming guide](functions.md) and [multi-file examples](../projects). Functions expand before execution. There is no recursive call stack or dynamic dispatch. |
| Control flow | Use early returns, pattern matching, bounded loops, size parameters and integer expressions in types. | [Grammar](syntax.md) and [bounded encoder](../programs/varint.cw). A loop limit requires proof that the loop exits within the stated iteration count. |
| Memory and errors | Keep private state per instance. Handle expected errors as values. Commit changes on success or reset on a detected fault and request the fallback. | [Structured limits](functions.md#limits-of-this-implementation) and [typed replies](../programs/credit.cw). A fixed guest page does not include host memory, queues or the engine stack. |
| Contracts | Prove every definition, including unused helpers. Check whether a contract uniquely determines outputs and optionally new state. Review the delivered guest separately. | [Verification](verification.md) and [contract checks](contracts.md). A unique answer can still encode a wrong requirement. A failed proof attempt can be inconclusive. |
| Regression tests | [Capture](../projects/window) a failing call history from initialization. Recheck the failure with Lean and run the test after a repair. | [Replay rules](verification.md#check-a-counterexample). No file on timeout, unreachable state or failed replay. A passing test cannot establish an all-input claim. |
| Timing | Analyze isolated invocations, periodic reservations and sporadic handlers on a shared FIFO queue. Include the fault path. | [Systems](systems.md) and [events](events.md). The models assume bounded execution, service and I/O. There is no general proof for an arbitrary scheduler. |
| Communication | Analyze end-to-end freshness, sample delivery and clock uncertainty under specified bounds. Exercise process images and adapters. | [Routes](routes.md) and [host experiments](domain.md). The examples supply hypothetical bounds. A real network and devices require independent evidence. |
| Developer tools | Create a project, inspect signatures, format, test, trace and simulate programs. Use the [editor](https://ox24.github.io/clockwing/editor.html) or [VS Code](../editors/README.md). | The browser executes the compiler and guest locally. Run the independent Lean checks separately. |

The full [design rationale](models.md) explains why ordinary functions and activation policies are separate. See [0.7.0](https://github.com/Ox24/clockwing/releases/tag/v0.7.0) for the earlier task, block and periodic system model. These sources remain supported.

### Public interfaces and private helpers

- [x] Add [named modules](functions.md#publish-a-module), local imports, aliases and private functions. Resolve names in dependency order without changing the existing project file format.
- [x] Check [two libraries](../projects/features/) that share public and private names. Reject unauthorized access, duplicate bindings and dependency cycles. [Prove](../proofs/Interfaces.lean) every listed export has an explicit declaration in the original token stream.
- [x] Preserve source locations in the editor and reject an outdated source proof even when a private rename leaves executable bytes unchanged. Check all eleven definitions separately from the deployed entry.
- [x] [Compare](../research/results/modules.json) 256 pairs of stateful programs across the CLI, browser, independent reader and guest. All 256 pairs have identical bytes. Exchanging the imports changes results in exactly 240 cases.
- [x] Check the [client’s exact behavior](../projects/features/Specification.lean.inc) for every size and [prove a defect](../projects/features/Mutant.lean.inc) that passed its range contracts and nine initial tests. Include the distinguishing input in the editor.

**Upgrade from 0.8.2.** Existing files keep their ordered top-level declarations. Introduce `module` explicitly when names should stay local. Keep `.cwp` order stable and regenerate proof packages after moving or renaming code. There is no separate binary linker or reuse of compiled proof results.

### Reproducible counterexamples

- [x] Identify the failing function, its source location, the expanded instruction and the chosen arguments and prior state. Preserve helper calls and project locations.
- [x] Export a test only after [replaying the printed calls](../src/compiler/functions/execute/regression.rs) from initialization. Keep existing files. Distinguish unreachable cells, search limits, invalid witnesses and timing rejections.
- [x] Prove that a [confirmed failure](../proofs/Counterexample.lean) refutes the universal library claim. Check a multi-file case with the [independent reviewer](../tools/review_case.py).
- [x] Compare the browser, native compiler and a finite reachability oracle on [4,374 programs](../research/results/replay.json). Check each exported test before and after the repair. Use Lean to evaluate each recorded example independently.
- [x] Publish the [exercise](https://ox24.github.io/clockwing/editor.html?example=window), [history theorem](../projects/window/Behavior.lean.inc), [negative example](../projects/window/Mutant.lean.inc), [editor support](../editors) and [paper](../paper).

**Upgrade from 0.8.1.** Existing `expect` and `refuse` checks keep their meanings. Use `accept` to demand success without requiring a specific result. The guest interface and local price model are unchanged. Diagnostics now include a zero-based instruction number and explain timing rejections. Recreate generated evidence with the matching release.

### Fixed-size array transformations in [0.8.1](https://github.com/Ox24/clockwing/releases/tag/v0.8.1)

- [x] Specify [scope, evaluation order, shape and failures](syntax.md#expressions). The [compiler](../src/compiler/functions/lower/expression.rs) charges the body at each position. The [reference reader](../proofs/FunctionCode.lean) traverses the same source independently.
- [x] Check [511 labelled sources in 0.8.1](https://github.com/Ox24/clockwing/blob/v0.8.1/research/results/frontends.json) in both readers. The negative cases cover variable output lengths, bad indices, invalid element types and resource limits.
- [x] Compare ordinary and timed execution for [32 pairs of programs](../research/results/maps.json). The direct WebAssembly modules within each pair are identical.
- [x] Prove [ordered construction](../proofs/Maps.lean), an exact [transpose](../programs/Transpose.lean.inc) and [minimum edit distance](../programs/Edit.lean.inc). Check [two new wrong programs](specifications.md#two-ways-to-pass-a-weak-check) against the original specifications.
- [x] Include the [guide](functions.md#build-an-array-with-map), [editor examples](https://ox24.github.io/clockwing/editor.html?example=transpose&panel=trace), [VS Code support](../editors) and [paper](../paper) in the same version.

**Upgrade from 0.8.0.** Existing explicit loops and calls named `map(...)` remain valid. A binder only starts before `name in`. There is no change to the guest interface or the local host model. Regenerate proof text from the reviewed source with the new toolchain. Check old proof files with their original release. Recheck every deadline and delivered file after recompilation. The release checker also compares archived sources and generated files against the reference build.

## Next milestone · 0.8.4

**Periodic jobs and sporadic events on one processor.** The current proofs cover separate deployment models. A combined workload needs one service guarantee and a bound on all competing arrivals. Until that is established, passing both individual checks cannot authorize a shared processor.

- [ ] Specify the release rule, admission assumptions, dispatch order and the treatment of simultaneous events, late work and faults.
- [ ] Bound interference, queue depth, completion and memory for every legal arrival pattern under an explicit processor contract.
- [ ] Check the original manifest and exact guest files independently. Include a passing workload and a deadline miss with a reproducible trace. Label a failed sufficient condition separately from a demonstrated miss.
- [ ] Cross-check the calculation against a separate simulator. Include simultaneous arrivals, long idle periods, minimum separation and reset behavior.
- [ ] Update the CLI, paper, examples, browser workbench and roadmap with the result and remaining limitations.

## Planned work

These priorities are ordered. They have no assigned release date.

1. **Retained samples across nodes.** Track the age of a value kept in private state when a later output uses it. Include a counterexample where the newest packet meets the freshness bound and the older value changes the answer.
2. **State invariants.** Let a programmer state a property of stored values. Check that the initial values establish it, every admitted call preserves it and the fault reset restores it. Keep this claim separate from safety for arbitrary old states.
3. **Larger programs.** Study proof reuse across calls. Keep the connection to the deployed binary, stack requirements and a time bound for each call path.

## Open research

| Question | Evidence needed before claiming support |
|---|---|
| Which costs can be justified on a particular target? | Identify processor, runtime, scheduler, build and I/O path. Justify worst-case costs, service and interference. Replay adverse traces to challenge the assumptions. A measured maximum alone cannot justify a hard upper bound. |
| Can a component safely cross a machine boundary? | Compose clock offset, drift, network delay, loss and recovery bounds. Replay delayed and repeated messages through multiple nodes. Include an example that meets every local deadline but violates the end-to-end requirement. |
| Can larger programs stay practical to verify? | Compare current expansion with a modular proof of bounded work, including stored values and generated bytes. Report checking cost and counterexamples on unrelated workloads. |

The current target deliberately excludes guest heap allocation, blocking I/O, recursion and unbounded loops. Raising a limit requires a new argument about work and storage. There is no announced production or safety certification milestone.

## Release cycle

Releases follow completed work. Small compatible changes can ship as patch releases. A change to source meaning or a deployment contract needs a migration note and a separate compatibility review. There is no calendar promise or stable 1.0 ABI.

1. **Specify** the programming problem, semantics, limits and a failing example. Record the evidence that would justify the feature.
2. **Implement and challenge** the compiler, reference execution and checker. Run positive and negative tests, including any affected resource or deadline boundary. Keep proofs, simulations and measurements distinct.
3. **Review a candidate** against the [reproduction guide](../README.md#build-and-reproduce). Check example code and numbers in the paper, README, tutorials and editor. Match the tool versions, citation and roadmap to the candidate.
4. **Publish and verify** the exact revision with release notes, packages and checksums. Inspect the downloaded tools, online and offline documentation, paper, project page, [research homepage](https://ox24.github.io/#clockwing) and [GitHub profile](https://github.com/Ox24). Move completed items to the release record and name the next milestone.

## Check a complete release

Run the [reproduction steps](../README.md#build-and-reproduce) in a trusted checkout at the release tag. Keep the two reference executables and the original [editor package](../editors/README.md) outside the directory of downloads. From the project root, substitute their locations in this command.

```sh
python tools/check_release.py downloads --windows builds/clockwing.exe --linux builds/clockwing --editor builds/clockwing-editor.vsix
```

The directory must contain exactly the published files. The check compares `SHA256SUMS`, the seven papers, the editor extension, the entries and permissions of all three kits, their inner checksum files and the revision in `SOURCE.txt`. It compares every shared file with the checkout or a generated build output. It does not execute programs from the downloads or extract them. Run `python -O tools/test_release.py` for the negative tests, including a changed file with a freshly computed manifest.

Matching a binary with a supplied reference establishes identity with that reference. It does not independently justify the compiler, prove the target costs or establish who built the file. Different build environments can change the bytes. Record the toolchain and platform, and investigate a mismatch before relying on the result.
