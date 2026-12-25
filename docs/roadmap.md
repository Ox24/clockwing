# Clockwing development roadmap

[Public roadmap](https://ox24.github.io/clockwing/roadmap.html) · [Current release](https://github.com/Ox24/clockwing/releases/tag/v0.8.1) · [Release history](https://github.com/Ox24/clockwing/releases) · [Builds](https://github.com/Ox24/clockwing/actions)

Clockwing 0.8.1 is a research preview. Use simulated I/O in an isolated environment. The [execution notice](https://ox24.github.io/clockwing/#caution) applies to the tools, examples and generated programs.

This file tracks decisions and acceptance tests. The release tag records what shipped. Targets may move when a design changes or a proof fails.

## Released in 0.8.1

| Area | What you can do | Evidence and limits |
|---|---|---|
| Programs | Write and call typed functions, construct arrays with `map` and use local variables, records, optional values and enums with data. Split a program across files. | [Programming guide](functions.md) and [multi-file examples](../projects). Functions expand before execution. There is no recursive call stack or dynamic dispatch. |
| Control flow | Use early returns, pattern matching, bounded loops, size parameters and integer expressions in types. | [Grammar](syntax.md) and [bounded encoder](../programs/varint.cw). A loop limit requires proof that the loop exits within the stated iteration count. |
| Memory and errors | Keep private state per instance. Handle expected errors as values. Commit changes on success or reset on a detected fault and request the fallback. | [Structured limits](functions.md#limits-of-this-implementation) and [typed replies](../programs/credit.cw). A fixed guest page does not include host memory, queues or the engine stack. |
| Contracts | Prove every definition, including unused helpers. Check whether a contract uniquely determines outputs and optionally new state. Review the delivered guest separately. | [Verification](verification.md) and [contract checks](contracts.md). A unique answer can still encode a wrong requirement. A failed proof attempt can be inconclusive. |
| Timing | Analyze isolated invocations, periodic reservations and sporadic handlers on a shared FIFO queue. Include the fault path. | [Systems](systems.md) and [events](events.md). The models assume bounded execution, service and I/O. There is no general proof for an arbitrary scheduler. |
| Communication | Analyze end-to-end freshness, sample delivery and clock uncertainty under specified bounds. Exercise process images and adapters. | [Routes](routes.md) and [host experiments](domain.md). The examples supply hypothetical bounds. A real network and devices require independent evidence. |
| Developer tools | Create a project, inspect signatures, format, test, trace and simulate programs. Use the [editor](https://ox24.github.io/clockwing/editor.html) or [VS Code](../editors/README.md). | The browser executes the compiler and guest locally. Run the independent Lean checks separately. |

The full [design rationale](models.md) explains why ordinary functions and activation policies are separate. See [0.7.0](https://github.com/Ox24/clockwing/releases/tag/v0.7.0) for the earlier task, block and periodic system model. These sources remain supported.

### Fixed-size array transformations

- [x] Specify [scope, evaluation order, shape and failures](syntax.md#expressions). The [compiler](../src/compiler/functions/lower/expression.rs) charges the body at each position. The [reference reader](../proofs/FunctionCode.lean) traverses the same source independently.
- [x] Check [511 labelled sources](../research/results/frontends.json) in both readers. The negative cases cover variable output lengths, bad indices, invalid element types and resource limits.
- [x] Compare ordinary and timed execution for [32 pairs of programs](../research/results/maps.json). The direct WebAssembly modules within each pair are identical.
- [x] Prove [ordered construction](../proofs/Maps.lean), an exact [transpose](../programs/Transpose.lean.inc) and [minimum edit distance](../programs/Edit.lean.inc). Check [two new wrong programs](specifications.md#two-ways-to-pass-a-weak-check) against the original specifications.
- [x] Include the [guide](functions.md#build-an-array-with-map), [editor examples](https://ox24.github.io/clockwing/editor.html?example=transpose&panel=trace), [VS Code support](../editors) and [paper](../paper) in the same version.

**Upgrade from 0.8.0.** Existing explicit loops and calls named `map(...)` remain valid. A binder only starts before `name in`. There is no change to the guest interface or the local host model. Regenerate proof text from the reviewed source with the new toolchain. Check old proof files with their original release. Recheck every deadline and delivered file after recompilation. The release checker also compares archived sources and generated files against the reference build.

## Next milestone · 0.8.2

**Reproduce proof failures in tests.** When a proof fails with a concrete counterexample, a programmer should be able to save the case, fix the program and keep a regression test. The existing diagnostic reports a witness. The next step is a checked route from that witness to a repeatable test.

- [ ] Report the failed obligation, the expression or source location, the typed call and the prior state.
- [ ] Export a regression only after reproducing the actual failure from initialization. Preserve existing files.
- [ ] Distinguish a failure that needs an arbitrary old state from a reachable call history. Never invent expected answers or export a timeout as a counterexample.
- [ ] Show the test failing on the original code and passing after a repair. Include stateful programs, helpers and a project with several files. Verify the corrected implementation separately.
- [ ] Update the CLI, browser guide, editor support, evidence, paper and both public pages together.

## Planned work

These priorities are ordered. They have no assigned release date.

1. **Reusable libraries.** Give multi-file projects explicit public names and private helpers. Test two modules with the same private name, a missing export and a cyclic dependency. Bind the proof to the resolved files and check that modifying a dependency invalidates it.
2. **Mixed release policies.** Study scheduled work and sporadic arrivals on the same processor. Require an interference bound covering every legal arrival, a queue bound, a fault path and a reproducible deadline miss before offering this as an admission check.
3. **Retained samples across nodes.** Track the age of a value kept in private state when a later output uses it. Include a counterexample where the newest packet meets the freshness bound and the older value changes the answer.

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
