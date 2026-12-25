# Clockwing development roadmap

[Public roadmap](https://ox24.github.io/clockwing/roadmap.html) · [Current release](https://github.com/Ox24/clockwing/releases/tag/v0.8.10) · [Release history](https://github.com/Ox24/clockwing/releases) · [Builds](https://github.com/Ox24/clockwing/actions)

Clockwing 0.8.10 is a research preview. Use simulated I/O in an isolated environment. The [execution notice](https://ox24.github.io/clockwing/#caution) applies to the tools, examples and generated programs.

This file tracks decisions and acceptance tests. The release tag records what shipped. Targets may move when a design changes or a proof fails.

## Released in 0.8.10

| Area | What you can do | Evidence and limits |
|---|---|---|
| Programs | Write and call typed functions, construct arrays with `map`, reduce sequences with [`fold`](folds.md) and use local variables, records, optional values and enums with data. Split a program into [modules](functions.md#publish-a-module) with explicit exports. | [Programming guide](functions.md) and [multi-file examples](../projects). Functions expand before execution. There is no recursive call stack or dynamic dispatch. |
| Computation | Reuse calculations within and across calls to a pure helper. Inspect the assigned registers. | [Rule and proofs](sharing.md). At most 1,024 requests and 256 retained instructions. No cross-call runtime cache. |
| Control flow | Use early returns, pattern matching, bounded loops, size parameters and integer expressions in types. | [Grammar](syntax.md) and [bounded encoder](../programs/varint.cw). A loop limit requires proof that the loop exits within the stated iteration count. |
| Memory and errors | Keep private state per instance. Handle expected errors as values. Commit changes on success or reset on a detected fault and request the fallback. | [Structured limits](functions.md#limits-of-this-implementation) and [typed replies](../programs/credit.cw). A fixed guest page does not include host memory, queues or the engine stack. |
| Data dependencies | Bound how many earlier successful calls can affect a return value. Trace retained samples to their generation and measure age at handoff. | [History contracts](history.md) and [loss recovery](../projects/restart). The analysis is conservative. The time bound requires separate network and execution assumptions. |
| Contracts | Prove every definition, including unused helpers. Check whether a contract uniquely determines outputs and optionally new state. Review the delivered guest separately. | [Verification](verification.md) and [contract checks](contracts.md). A unique answer can still encode a wrong requirement. A failed proof attempt can be inconclusive. |
| State lifetime | [Restart a child and its descendants](recovery.md) on the current call. | Only unconditional steps. A runtime fault still resets the entire entry. A communication bound requires separate availability assumptions. |
| Proof reuse | [Check projects together](reuse.md) and inspect the assignment per function. | Up to eight documents in a single session. A complete matching declaration and image are required. No cross-build cache or timing transfer. |
| Regression tests | [Capture](../projects/window) a failing call history from initialization. Recheck the failure with Lean and run the test after a repair. | [Replay rules](verification.md#check-a-counterexample). No file on timeout, unreachable state or failed replay. A passing test cannot establish an all-input claim. |
| Timing | Analyze isolated invocations, periodic reservations, sporadic handlers and mixed FIFO workloads. Include the fault path. Verify a concrete deadline counterexample. | [Periodic](systems.md), [sporadic](events.md) and [mixed](mixed.md) models. The assumptions cover releases, execution, service and I/O. There is no general proof for an arbitrary scheduler. |
| Communication | Analyze end-to-end freshness, sample delivery and clock uncertainty under specified bounds. Exercise process images and adapters. | [Routes](routes.md) and [host experiments](domain.md). The examples supply hypothetical bounds. A real network and devices require independent evidence. |
| Developer tools | Create a project, inspect signatures, format, test, trace and simulate programs. Use the [editor](https://ox24.github.io/clockwing/editor.html) or [VS Code](../editors/README.md). | The browser executes the compiler and guest locally. Run the independent Lean checks separately. |

The full [design rationale](models.md) explains why ordinary functions and activation policies are separate. See [0.7.0](https://github.com/Ox24/clockwing/releases/tag/v0.7.0) for the earlier task, block and periodic system model. These sources remain supported.

### Ordered folds with typed accumulators

- [x] Specify the [syntax](syntax.md#expressions), evaluation order, scope, range bounds and empty selection. Check the initial value and every proposed update.
- [x] Carry an [optional record](../projects/fold/cheapest.cw) that keeps the first minimum. Cover signed endpoints, intermediate overflow, an inactive call and the maximum range of 128 positions.
- [x] Prove [ordered selection and first error](../proofs/Iterations.lean). Check each of the [four digits](../projects/fold/Meaning.lean.inc) against the returned number and the exact effect of 128 increments.
- [x] Compare [five pairs](../research/results/folds.json) against explicit loops. All five produced identical WebAssembly. Both forms together passed 27,234 valid calls. They reported 388 assertion failures and 10 late completions in separate tests.
- [x] Add [the trace](https://ox24.github.io/clockwing/editor.html?example=decimal&panel=trace), a VS Code snippet, [verification commands](folds.md) and the study in the [paper](../output/pdf/clockwing-language.pdf).

**Upgrade from 0.8.9.** `fold` before a name and `in` introduces an expression. Calls to functions named `fold` keep their meaning. Refresh the compiler and editor together. Regenerate proof scripts and versioned plans. Check budgets and deadlines when changing a loop because equivalence of the five examples does not imply identical costs for every rewrite.

### Scoped restart and recovery after loss in [0.8.9](https://github.com/Ox24/clockwing/releases/tag/v0.8.9)

- [x] Define the [restart rule](recovery.md) in both readers and the trace interpreter. Check initialization, invariants, nested state, strict evaluation and the cost of selecting the seed.
- [x] Prove that restarting the left branch cannot change the right branch on completed histories. Verify the [encoder and decoder](../projects/decoder) together for all 65,536 values and every admissible decoder state.
- [x] Define [two endpoints](../projects/recovery), wrap, stale and missing frames, duplicates, forced restart, ambiguous jumps and the first valid difference. Remove the restart clause and reproduce a two-call failure.
- [x] Check [1,000 communication histories](../research/results/recovery.json) and [8,192 pairs of deliveries](../research/results/mailbox-recovery.json). Bound the age of both samples and recovery time under explicit clock, service and availability assumptions.
- [x] Compare exact binaries and verify local deadlines, including failure paths. Publish a [runnable example](https://ox24.github.io/clockwing/recovery.html), [source proofs](../projects/recovery/Receiver.lean.inc) and a revised [paper](../output/pdf/clockwing-language.pdf).

**Upgrade from 0.8.8.** Existing steps preserve their history on a normal call. Add `restart if` only when a new state lifetime begins. Recheck instruction budgets after adding a condition. Regenerate proof scripts and plans with the new compiler.

### Proofs shared between projects in [0.8.8](https://github.com/Ox24/clockwing/releases/tag/v0.8.8)

- [x] Specify when [a verified definition can be used again](reuse.md). Compare tokens through a complete declaration and check the full image and both sources independently. Reject the wrong checker version.
- [x] Prove [transfer](../proofs/Reuse.lean) and [coverage in document order](../proofs/GroupReview.lean). Refuse invalid dependencies, changed contracts and substituted evidence. Fall back to fresh work when no assignment is possible.
- [x] Check [a pixel encoder and a counter reader](../projects/wire) together. Prove the two application results for all valid frames. Check each deployment and compiled guest separately.
- [x] Compare [512 source pairs](../research/results/reuse.json), 131,072 simulated calls and [six paired trials](../research/results/group-trials.json). The conservative prefix rule assigned 120 of 896 matching helper images to earlier proofs.
- [x] Add an [editable comparison](https://ox24.github.io/clockwing/proofs.html), the assignment table, [a fixed reviewer](../tools/review_group.py), [negative tests](../tools/CheckReuse.lean) and a revised [paper](../output/pdf/clockwing-language.pdf).

**Upgrade from 0.8.7.** Existing sources and single-project commands keep their meaning. Add `--with` for up to eight documents in one session. Plans are data and require the matching checker version. Recreate exact proof files after any source change. No saved cache is required.

### Sharing pure calculations in [0.8.7](https://github.com/Ox24/clockwing/releases/tag/v0.8.7)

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

## Next milestone · 0.8.11

**Relationships between histories.** Track equality and complementary Boolean values across calls. Establish when those facts let a result forget earlier inputs, even if a single cell could retain them.

- [ ] Define how the analysis establishes and preserves a relation through initialization, commit and reset.
- [ ] Check the relation independently. Reject a changed initializer, a mismatched write or a failure path that violates it.
- [ ] Repeat all 2,187 history claims. Explain each of the 21 conservative refusals and report any that remain. Require zero false acceptances against the finite oracle.
- [ ] Replay the affected traces and document changes to proof size, program cost and deployment checks.

## Planned work

These priorities are ordered. They have no assigned release date.

1. **Physical timing evidence.** Document a target, measure dispatch and memory costs and identify the remaining assumptions required for worst-case execution-time analysis.
2. **More precise proof reuse.** Track relevant dependencies so an unrelated earlier edit need not invalidate later proofs. Compare the result against the 776 equal images checked again in the initial study.
3. **Larger verified programs.** Study how to verify calls without expanding every body. Preserve the link from source contracts to actual binary costs.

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
