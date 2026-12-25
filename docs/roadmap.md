# Clockwing development roadmap

[Public roadmap](https://ox24.github.io/clockwing/roadmap.html) · [Current release](https://github.com/Ox24/clockwing/releases/tag/v0.8.7) · [Release history](https://github.com/Ox24/clockwing/releases) · [Builds](https://github.com/Ox24/clockwing/actions)

Clockwing 0.8.7 is a research preview. Use simulated I/O in an isolated environment. The [execution notice](https://ox24.github.io/clockwing/#caution) applies to the tools, examples and generated programs.

This file tracks decisions and acceptance tests. The release tag records what shipped. Targets may move when a design changes or a proof fails.

## Released in 0.8.7

| Area | What you can do | Evidence and limits |
|---|---|---|
| Programs | Write and call typed functions, construct arrays with `map` and use local variables, records, optional values and enums with data. Split a program into [modules](functions.md#publish-a-module) with explicit exports. | [Programming guide](functions.md) and [multi-file examples](../projects). Functions expand before execution. There is no recursive call stack or dynamic dispatch. |
| Computation | Reuse calculations within and across calls to a pure helper. Inspect the assigned registers. | [Rule and proofs](sharing.md). At most 1,024 requests and 256 retained instructions. No cross-call runtime cache. |
| Control flow | Use early returns, pattern matching, bounded loops, size parameters and integer expressions in types. | [Grammar](syntax.md) and [bounded encoder](../programs/varint.cw). A loop limit requires proof that the loop exits within the stated iteration count. |
| Memory and errors | Keep private state per instance. Handle expected errors as values. Commit changes on success or reset on a detected fault and request the fallback. | [Structured limits](functions.md#limits-of-this-implementation) and [typed replies](../programs/credit.cw). A fixed guest page does not include host memory, queues or the engine stack. |
| Data dependencies | Bound how many earlier successful calls can affect a return value. Trace retained samples to their generation and measure age at handoff. | [History contracts](history.md) and [loss recovery](../projects/restart). The analysis is conservative. The time bound requires separate network and execution assumptions. |
| Contracts | Prove every definition, including unused helpers. Check whether a contract uniquely determines outputs and optionally new state. Review the delivered guest separately. | [Verification](verification.md) and [contract checks](contracts.md). A unique answer can still encode a wrong requirement. A failed proof attempt can be inconclusive. |
| Regression tests | [Capture](../projects/window) a failing call history from initialization. Recheck the failure with Lean and run the test after a repair. | [Replay rules](verification.md#check-a-counterexample). No file on timeout, unreachable state or failed replay. A passing test cannot establish an all-input claim. |
| Timing | Analyze isolated invocations, periodic reservations, sporadic handlers and mixed FIFO workloads. Include the fault path. Verify a concrete deadline counterexample. | [Periodic](systems.md), [sporadic](events.md) and [mixed](mixed.md) models. The assumptions cover releases, execution, service and I/O. There is no general proof for an arbitrary scheduler. |
| Communication | Analyze end-to-end freshness, sample delivery and clock uncertainty under specified bounds. Exercise process images and adapters. | [Routes](routes.md) and [host experiments](domain.md). The examples supply hypothetical bounds. A real network and devices require independent evidence. |
| Developer tools | Create a project, inspect signatures, format, test, trace and simulate programs. Use the [editor](https://ox24.github.io/clockwing/editor.html) or [VS Code](../editors/README.md). | The browser executes the compiler and guest locally. Run the independent Lean checks separately. |

The full [design rationale](models.md) explains why ordinary functions and activation policies are separate. See [0.7.0](https://github.com/Ox24/clockwing/releases/tag/v0.7.0) for the earlier task, block and periodic system model. These sources remain supported.

### Sharing pure calculations

- [x] Define `shared fn` and [the scope of reuse](sharing.md). Distinguish arguments, guards, size specializations and private state. Keep all explicit checks and writes.
- [x] Prove [equivalence of the two register programs](../proofs/Sharing.lean), including the first failed check. Bind it to the [delivered guest](../proofs/Clockwing/GuestSharing.lean). Check each printed assignment with the independent expansion.
- [x] [Compare 88 pairs](../research/results/sharing.json). On 35,200 simulated calls all fault codes and output bytes agreed. The transformation reduced the instruction count in 48 pairs. Under one illustrative profile the number meeting 80 µs rose from 20 to 40.
- [x] Exercise [a program with 542 requests](../projects/pulse/windows.cw) that exceeds the limit before sharing. All 64 assertions and all eight writes fit in the 248 retained instructions.
- [x] Add an [interactive register view](https://ox24.github.io/clockwing/editor.html?example=pulse&panel=ir), the `ir --slots` table, [cross-checks](../tools/test_sharing.py), new proof examples, a VS Code snippet and an updated paper.

**Upgrade from 0.8.6.** Reuse is opt-in. Existing functions preserve their instruction order and counts. `shared` before `fn` is a modifier and remains a valid ordinary name elsewhere. A changed assignment can move a failure to a different register. Regenerate certificates and match the original check through `ir --slots`. The [reviewer](../tools/review_library.py) reports the mapping as `slots` for definitions that reused values.

### State invariants in [0.8.6](https://github.com/Ox24/clockwing/releases/tag/v0.8.6)

- [x] Define `invariant` over private persistent cells, including arrays and typed optional values. Cover families, nested owners, simultaneous updates and resets in the [language guide](invariants.md).
- [x] Prove [initialization and preservation](../proofs/Invariants.lean). Show that every finite history of calls to the [decoded guest](../proofs/Clockwing/GuestState.lean) preserves the predicate, including pending and failed calls.
- [x] Distinguish induction from reachability in [2,916 programs](../research/results/invariants.json). Check 1,098 inductive cases, reproduce 1,728 reachable failures and distinguish the 90 predicates that need strengthening. Reject invalid initial values.
- [x] Check [a running sum](../projects/rolling) in three sizes. Verify all byte histories for the four-sample entry, including initialization after a reset. Meet 126 µs and reject 125 µs under the example costs.
- [x] Provide interactive [examples and counterexamples](https://ox24.github.io/clockwing/invariants.html), independent source and guest checks, downloads and a revised [paper](../output/pdf/clockwing-language.pdf).

**Upgrade from 0.8.5.** Existing programs have no implicit new checks. A clause adds two charged checks and the expressions they consume. Recompile, inspect the listing, verify the host and regenerate proofs after adding one. The guest interface is unchanged.

### Retained samples and communication links in [0.8.5](https://github.com/Ox24/clockwing/releases/tag/v0.8.5)

- [x] Prove [history contracts](../proofs/Retention.lean) for successful calls, including size parameters and stateful instances. Check the original source with a separate reader.
- [x] Compare 2,187 declarations against exact truth tables for 729 two-bit programs. The [checker](../research/results/retention.json) establishes 1,029 of 1,050 true claims. It refuses 21 true claims and accepts no false claim in this family.
- [x] Show that the same newest packet can yield opposing decisions. The [external specification](../projects/trend/Trend.lean.inc) relates the two program histories to a 1,978 µs sample at handoff. A requirement of 1,977 µs fails while all three local deadlines hold.
- [x] Replay 73,450 jobs over 522 traces, including message loss and recovery. Compare the returned bytes and status with the [independent calendar](../research/lineage.mjs) and the compiled guests. Demonstrate a [two-sample restart](../projects/restart) separately.
- [x] Publish the [history workbench](https://ox24.github.io/clockwing/history.html), [delay line](../projects/delay), checks and [paper](../output/pdf/clockwing-language.pdf).

**Upgrade from 0.8.4.** A function can declare `history N` after its optional operation budget. Existing declarations without this clause still compile. The clause leaves the executable unchanged. The existing `route --replay` format remains available. Use `route --lineage` for extended CSV and `route --check` to check a proposed certificate with a trusted compiler. Regenerate proofs after upgrading.

### Periodic jobs and sporadic events on one processor in [0.8.4](https://github.com/Ox24/clockwing/releases/tag/v0.8.4)

- [x] Specify the [release rules](mixed.md), dispatch order, cost bounds and fault behavior. Prove a per-job bound for every arrival order, including ties. Link the calculation to the original manifest, sources, profiles and deployed WebAssembly.
- [x] [Prove](../proofs/Mixed.lean) the bound on pending work and the number of queue positions, including the running job. Cover every release through the requested horizon, and check guest memory separately.
- [x] Reproduce both an [admitted workload](../events/mixed.cws) and a [complete counterexample](../events/tie.txt). The [refutation theorem](../proofs/Clockwing/Miss.lean) checks a missed deadline for every service duration at the selected dispatch cost.
- [x] Cross-check time, capacity and release ordering on [67,404 releases across 7,169 traces](../research/results/mixed.json). Include both tie orders, a long idle interval, minimum event gaps and fresh replays.
- [x] Export the [two types of proof](https://ox24.github.io/clockwing/mixed.html) separately. Reproduce the result with the CLI and the independent reviewer. Check the paper, docs and workbench against the records.

**Upgrade from 0.8.3.** Existing `system` and `events` commands retain their respective meanings. Use an explicit `mixed` manifest for a single queue with both release classes. Regenerate proof inputs after changing an offset, source, guest or cost assumption. With `--witness`, success means a deadline miss was demonstrated.

### Public interfaces and private helpers in [0.8.3](https://github.com/Ox24/clockwing/releases/tag/v0.8.3)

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

## Next milestone · 0.8.8

**Reuse proofs for unchanged definitions.** Large programs spend time rechecking the same library. Establish when a proof about a function can survive edits to another part of a project.

- [ ] Define the exact scope of reusable evidence. Include the resolved definition, concrete types and size, reachable dependencies, contracts, relevant assumptions and checker version.
- [ ] Show the same checked definition can serve callers in two different projects. Preserve the source and guest link in both cases.
- [ ] Reject changed dependencies, wrong contracts, substituted evidence and an unsupported checker version. A missing proof should allow a fresh check.
- [ ] Recompute the caller's memory and timing obligations and validate the final guest independently. A recycled function proof conveys no target timing evidence.
- [ ] Publish a comparison of fresh and repeated builds, the rejected cases and reproducible commands.

## Planned work

These priorities are ordered. They have no assigned release date.

1. **Recovery after message loss.** Specify how old state, repeated messages and restart behavior affect the first output after communication resumes.
2. **Relationships between histories.** Track equal or complementary cells across calls. Measure the effect on the 21 conservative refusals in the history study.
3. **Physical timing evidence.** Document a target, measure dispatch and memory costs and identify the remaining assumptions required for worst-case execution-time analysis.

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
