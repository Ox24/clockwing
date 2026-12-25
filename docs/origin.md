# Review a program from its source and WebAssembly

A deployable guest consists of the exact source, the host profile and a direct WebAssembly file. Clockwing can check the relationship among all three. The most useful final result is the statement [`ClockwingFront.Delivered`](../proofs/Clockwing/Origin.lean). It is about a particular program and binary. The compiler as a whole remains ordinary, fallible software.

[Open the function editor](https://ox24.github.io/clockwing/editor.html) · [Open the task editor](https://ox24.github.io/clockwing/lab.html?task=merge) · [Check a multi-task project](systems.md) · [Read the paper](../output/pdf/clockwing-language.pdf)

## Check a function or project

From a native kit or checkout, run the following with the CLI on the path. Use a new destination directory.

```sh
clockwing verify programs/search.cw
clockwing verify programs/search.cw profiles/local.host --emit checked-search
clockwing attest programs/search.cw profiles/local.host checked-search/program.wasm --check checked-search/Origin.lean
python tools/review.py programs/search.cw profiles/local.host checked-search/program.wasm
```

The first command checks the definitions as a library. The second selects the timed entry, derives its register plan and checks the corresponding binary. The third compares the saved proof with a fresh proposal and checks the fresh text. The reviewer takes the original files and actual binary as data. It requires no generated Lean source.

For a [multi-file program](functions.md#multiple-files), pass the `.cwp` path in place of the source. The [project reader](../proofs/Project.lean) binds the manifest, exact ordered file bytes and the combined source. The export includes `units/`. A separate proof about the linked file alone omits those boundaries. A library may also have no timed entry, in which case only the first command applies.

## Which value reaches the guest

For a structured program, `Origin.slots` ties the request-to-register table to the source expansion. `Origin.sharing` connects the original operations to the retained program in the exact guest. `Review.sharing` repeats this step from frozen input files in the independent checker. The [pulse detector](sharing.md) illustrates the distinction between changing register numbers and changing which assertion fails.

## What survives a reset

Check [rolling.cw](../projects/rolling/rolling.cw) with `profiles/local.host`. The source requires the cache to equal the sum of the stored bytes. The proof `Origin.invariants` and the fixed reviewer's `Review.invariants` connect this declaration to the published values in the decoded guest. A completed call installs a checked update or restores the initial values. An unfinished call leaves the old values published. The [guest theorem](../proofs/Clockwing/GuestState.lean) quantifies over finite sequences of exported operations in the modeled interface. It cannot cover arbitrary host memory writes.

The source, guest and profile each matter. Changing `step 2` to `step 1` in a copy of the profile leaves the guest unchanged and reduces the modeled response from 126 µs to 78 µs. A price of 3 µs would require 174 µs and fails admission. Changing the publication reserve `commit 10` to `commit 9` changes the guest's own timing check. Reviewing the old binary with that profile fails. The [regression tests](../tools/test_invariants.py) check all three cases.

## Check the files

Extract the [0.8.10 kit](https://github.com/Ox24/clockwing/releases/tag/v0.8.10). Run the following in that directory. Use `.\clockwing.exe` on Windows. The native proof commands require Lean 4.19.0 and, for `attest`, Z3 4.15.3 on the path.

```sh
./clockwing prove blocks/merge.cw
./clockwing expand blocks/merge.cw profiles/local.host
./clockwing wasm blocks/merge.cw profiles/local.host merge.wasm
./clockwing attest blocks/merge.cw profiles/local.host merge.wasm
```

- `prove` visits 8 states and 64 transitions. The explorer can produce a counterexample without a solver.
- `expand` checks source elaboration, port layout, separate state and profile arithmetic. Its report includes 52 instructions, three block instances and three task cells.
- `wasm` writes an import-free file. Choose a new destination. A binary stream redirected by an older shell can be corrupted, so use the explicit file argument.
- `attest` adds the functional obligations, exact bytes and path bounds. It checks a successful Z3 initialization query and a universal counterexample query, then requires a Lean proof ending in `Origin.from_source`. The supplied binary must match the canonical direct build.

The [workbench](https://ox24.github.io/clockwing/lab.html?task=merge) also exports a ZIP containing your current `program.cw`, `target.host`, `direct.wasm`, `Expansion.lean`, `Origin.lean`, register listing and timing report. Extract it and run

```sh
clockwing expand program.cw target.host --check Expansion.lean
clockwing attest program.cw target.host direct.wasm --check Origin.lean
```

The browser generates proof text. It never asserts that Lean ran. The `--check` options compare the supplied text with fresh output and run the regenerated proof. `--lean` alone prints a proposal. A change to a comment can leave the binary unchanged while changing the exact source bytes in the theorem. Regenerate the bundle after any edit.

## Review without trusting the compiler

Use Python 3.11 or later and the pinned Lake and Lean from a trusted source tree. No Clockwing compiler, Wasm runtime or Z3 installation is needed for this route.

```sh
python tools/review.py blocks/merge.cw profiles/local.host blocks/generated/merge/direct.wasm --json
```

From a built checkout the last path is `dist/blocks/merge/direct.wasm`. To verify a browser export, substitute the three files from the ZIP. Keep the script and the project's Lean library in your own trusted checkout.

The checker produces a theorem named `Review.result` and a report that identifies the three files. For the supplied Merge guest the module size is 2,434 bytes and the caps are 239 operations before the gate, 63 after and 302 jointly, before external byte transfers. See [the recorded triples](../research/results/origins.json).

### Initialization is a separate property

A contract such as `requires false` makes every goal conditional on an impossible premise. A reviewer needs a witness that at least one initial call can actually succeed. The fixed checker tries offset zero with inputs in their declared ranges nearest zero. It checks a 128-byte input, writes the necessary nonzero bytes to an initialized module, calls `begin` with a healthy stamp and calls `finish` with the profile-derived gate reading. All responses must be successful.

For a program with a different starting condition, add `--example 0,1,1,1` to supply offset zero followed by three values in declaration order. An unsuccessful witness is inconclusive about other possible inputs. An accepted first call alone does not ensure every reachable state has a successor. Use the finite explorer for this additional question on small domains.

### What gets trusted

1. [review.py](../tools/review.py) reads bounded files as data and records their size and digest. [ReviewInput.lean](../proofs/ReviewInput.lean) proposes concrete values to a fixed proof. Source comments, path names and user expressions are never inserted as Lean syntax.
2. [Review.lean](../tools/Review.lean) checks the source, host and module literals by kernel reduction. It checks the listing and the theorem over arbitrary inputs and old states. It verifies both the encoder and the decoder and derives a successful initial execution.
3. The wrapper requires the expected theorem names, matching byte counts and the permitted standard axioms only. Unexpected diagnostics, proof holes and timeouts fail the check. The wrapper loads no submitted proof code.
4. The reader must trust the intended semantics, the Lean kernel and foundations, the checked project library, the data-loading and reporting path, and the machine used to perform the check. Confirm the bytes under review are exactly those you deploy. Digests make comparisons convenient. The theorem uses full byte lists.

## Trace the statement in Lean

| Part | Source | Property |
|---|---|---|
| Tokenization and precedence | [Lexer](../proofs/Lexer.lean), [Syntax](../proofs/Syntax.lean) | Read the supplied UTF-8 bytes under the language's lexical rules. Group operations by precedence and left association. |
| State predicates | [Induction](../proofs/Invariants.lean), [stored values](../proofs/Clockwing/GuestState.lean) | Prove equality of the entry and exit predicates after aligning reads and writes, then prove preservation at the guest boundary. |
| Source meaning | [Expansion](../proofs/Expansion.lean), [Templates](../proofs/Templates.lean) | Build typed lexical frames, instantiate earlier blocks and expand timers and edge operators. The elaboration defines the meaning of this source. |
| Private cells | [Isolation](../proofs/Isolation.lean) | Reads and staged writes from different scopes address distinct cells. A caller may still consume a child's exported value. |
| Local time | [HostProfile](../proofs/HostProfile.lean) | Verify the profile, memory allowance, clock budget, selected link phase and optional reaction bounds. |
| Arithmetic and contracts | [IR](../proofs/IR.lean), [Logic](../proofs/Clockwing/Logic.lean), [Invariant](../proofs/Clockwing/Invariant.lean) | Establish arithmetic, assertions, postconditions and inductive output and state ranges. The domain includes task preconditions. Block preconditions are caller obligations. |
| Actual file | [Artifact](../proofs/Clockwing/Artifact.lean), [Service](../proofs/Clockwing/Service.lean) | Confirm canonical byte encoding, decoded behavior, state, statuses, fallbacks and quantitative call bounds. |
| Complete triple | [Origin](../proofs/Clockwing/Origin.lean) | One theorem binds all three inputs. |
| Additional independent witness | [FirstScan](../proofs/FirstScan.lean) | An initial transaction actually succeeds in the decoded guest. |

The Rust compiler relocates register graphs for block instances. The Lean reader expands them using fresh frames. Equality on accepted files does not establish equivalence of the two readers for every untested input. A defect in the specified semantics can also be shared by every proof. The checks concern the restricted mathematical WebAssembly implementation. They do not prove execution time on a real engine, validate the deployed driver or establish a safe physical fallback.

## Choose a check by the question

| Question | Appropriate check |
|---|---|
| Where did this input go wrong? | `run` on a trace, then `prove` for a shortest reachable failure |
| Does any in-range state violate the claim? | `verify` for the symbolic queries and Lean obligations on the compiled plan |
| What did the source reader build? | `expand` and the `ir` listing |
| Does the file match the register plan? | [`refine`](refinement.md) |
| Does it implement this source under this profile? | `attest` or the independent checker |
| Can all tasks meet all deadlines under the chosen processor contract? | [`system --verify`](systems.md) or `review_system.py` |
| Do observed execution times contradict my budget? | `audit` on the host's records. An observed maximum does not prove a worst case. |

## Reproduce the review

```sh
python research/origins.py --kit --check
python research/language.py --kit --check
node research/blocks.mjs --kit --check
```

The last command rebuilds a native test runner with Rust. Omit `--kit` in a checkout after `python tools/build.py --verify`. The test tools [test_review.py](../tools/test_review.py), [test_bundle.py](../tools/test_bundle.py), [test_system_review.py](../tools/test_system_review.py) and [test_project.py](../tools/test_project.py) exercise altered source, valid but different binaries, vacuous assumptions, changed costs, invalid proofs and browser export identity.
