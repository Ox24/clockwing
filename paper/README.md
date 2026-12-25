# Clockwing

**A Programming Language for Real-Time Systems with Machine-Checked Deadline Contracts**

Timur Tasci · Independent research preprint · 25 December 2026 · Version 0.8.10

[Read the paper](../output/pdf/clockwing-language.pdf) · [BibTeX](language-citation.bib) · [Source](language.tex) · [Reproduction](../research/README.md) · [Run the examples](https://ox24.github.io/clockwing/editor.html)

A function can meet its postconditions even when they leave more than one answer open. A verified algorithm can also miss a deadline if its deployment omits a fault path. The paper develops these questions separately, then connects the source, host assumptions and exact WebAssembly file to a deadline at the host interface.

| Topic | Sections | Evidence |
|---|---|---|
| Write functions, search arrays, compose private histories | II | [Maximum](../programs/maximum.cw), [first match](../programs/search.cw), [prefix sums](../programs/prefix.cw), [size parameters](../programs/center.cw), [array construction](../programs/transpose.cw), [motion](../programs/motion.cw), [typed replies](../programs/credit.cw), [encoder](../programs/varint.cw) |
| Check a typed left fold | II, IV, XI | [Order and first error](../proofs/Iterations.lean), [application theorems](../projects/fold/Meaning.lean.inc), [five comparisons](../research/results/folds.json) |
| Restart a child and decode an interrupted stream | II, IV–V, XI | [Language rule](../docs/recovery.md), [decoder](../projects/decoder), [round-trip proof](../projects/decoder/RoundTrip.lean.inc) |
| Determine the first valid result after message loss | XI–XII | [Sender and receiver](../projects/recovery), [delivery theorem](../projects/recovery/Link.lean.inc), [event traces](../research/results/recovery.json), [timing vertices](../research/results/mailbox-recovery.json) |
| Reuse a proof across source projects | V, XI | [Two clients](../projects/wire), [coverage theorem](../proofs/GroupReview.lean), [512 source pairs](../research/results/reuse.json), [six paired trials](../research/results/group-trials.json) |
| Reuse pure calculations while preserving failures | II, IV, XI | [Pulse detector](../projects/pulse), [equivalence proof](../proofs/Sharing.lean), [guest connection](../proofs/Clockwing/GuestSharing.lean), [88 pairs](../research/results/sharing.json) |
| Prove an invariant from initialization through guest reset | II, V, XI | [Rolling sum](../projects/rolling), [library proof](../proofs/Invariants.lean), [guest proof](../proofs/Clockwing/GuestState.lean), [2,916 predicates](../research/results/invariants.json) |
| Bound the history of a result and prove an older input matters | II, IV, XI–XII | [Agreement proof](../proofs/Retention.lean), [2,187 history clauses](../research/results/retention.json), [three programs](../projects/trend), [two-input witness](../projects/trend/Trend.lean.inc), [522 traces](../research/results/lineage.json) |
| Resolve library names and check an exact client requirement | II, IV, XI | [Interface proof](../proofs/Interfaces.lean), [signed blocks](../projects/features/), [256 paired implementations](../research/results/modules.json) |
| Define explicit I/O and check state isolation | III–IV | [Thermal](../examples/thermal.cw), [Merge](../blocks/merge.cw), [ownership proof](../proofs/Isolation.lean) |
| Verify the source, minimum edit distance and the actual guest | V | [Edit](../programs/edit.cw), [Fixed proof](../tools/Review.lean), [six external specifications and four counterexamples](../docs/specifications.md) |
| Reproduce a violation and prove that another cannot arise | V–VI, XI | [Three-bit detector](../projects/window), [proof of failure](../proofs/Counterexample.lean), [dual-rail invariant](../projects/window/Rails.lean), [4,374-program study](../research/results/replay.json) |
| Check whether the contract determines an answer | VI | [Writer relation](../proofs/Contract.lean), [structural equality](../proofs/Projection.lean), [28 specifications](../research/results/values.json) |
| Prove the deadline, then compose releases | VII–IX | [Local admission](../proofs/LocalBounds.lean), [supply](../proofs/Supply.lean), [periodic reservations](../proofs/Clockwing/System.lean), [sporadic handlers](../proofs/Clockwing/Events.lean), [mixed arrivals](../proofs/Clockwing/Mixed.lean) |
| Construct a genuine overrun | IX–X | [Dispatch lower bound](../proofs/Clockwing/Miss.lean), [Execution witnesses](../systems/Boundary.lean.inc), [independent calendar](../research/system.mjs) |
| Evaluate the compiler and assess deployment assumptions | XI–XIV | [Nineteen function programs](../research/results/programs.json), [32 array comparisons](../research/results/maps.json), [72 programs with data-bearing cases](../research/results/variants.json), [9,234 local resource checks](../research/results/local.json), [40 size comparisons](../research/results/families.json), [384 control flow variants](../research/results/control.json), [14 explicit tasks](../research/results/origins.json), [FIFO study](../research/results/events.json), [mixed release calendar](../research/results/mixed.json) |
| Repeat the experiments from a release kit | XV | [Commands and dependencies](../research/README.md), [tested kits](https://github.com/Ox24/clockwing/releases/tag/v0.8.10) |

Run `python paper/language_figures.py` from the repository root with ReportLab installed. It checks the source, profile, guest and experiment records, then regenerates twelve vector figures, two operation tables and the paired verification timings. The example costs are hypothetical. A conditional deadline at handoff leaves the physical device path to be justified separately.

## Supporting studies

The earlier reports below answer narrower questions about scheduling, links, timers, output supervision, generated guest operations and device latches. They describe their own historical release versions.

### How Much Code Still Fits?

**Clockwing Contracts for Periodic Control Under Clock Uncertainty**

Timur Tasci · Independent research preprint · 24 December 2026 · Version 0.1.0

[Read the paper](../output/pdf/clockwing.pdf) · [BibTeX](citation.bib) · [Experiment record](../research/README.md) · [Scope of the proofs](../docs/verification.md)

### Which Sample Reaches the Fan?

**Two Age Bounds for Stateful Multi-Rate Control**

Timur Tasci · Independent technical note · 24 December 2026 · Version 0.2.0

[Read the note](../output/pdf/clockwing-routes.pdf) · [BibTeX](route-citation.bib) · [Interactive experiment](https://ox24.github.io/clockwing/route.html) · [Counting proof](../proofs/Cooling.lean)

A filter keeps one old reading. The newest sample may be 922 µs old at the fan handoff, while the other operand may be 1,922 µs old. The note derives a 73-term counting formula for the example and compares it to exhaustive phase maps, a separate event calendar and a proof in Lean. It also examines a lost packet and describes the symbolic comparison of the generated WebAssembly with the controller instructions.

### What Happens After the Last Result?

**A Clocked Output Guard for Periodic Controllers**

Timur Tasci · Independent technical note · 24 December 2026 · Version 0.3.0

[Read the note](../output/pdf/clockwing-guard.pdf) · [BibTeX](guard-citation.bib) · [Stall experiment](https://ox24.github.io/clockwing/studies.html#guard) · [Check two limits](https://ox24.github.io/clockwing/lab.html?task=diverter&limits=check) · [Lean model](../proofs/Guard.lean)

A submitted command can take effect after the sender has stopped. The note derives exact bounds on the time from the final accepted offer to fallback and the age of the current input while the command remains visible. It reports checks of eight digital circuits, including symbolic counterexamples for 22 altered designs.

### Has Enough Time Passed?

**Exact Response Bounds for a Sampled Delay**

Timur Tasci · Independent technical note · 24 December 2026 · Version 0.4.0

[Read the note](../output/pdf/clockwing-timer.pdf) · [BibTeX](timer-citation.bib) · [Interactive experiment](https://ox24.github.io/clockwing/timer.html) · [Lean model](../proofs/Timer.lean)

For a 1 ms scan period and a hold time of 2 ms, even a single tick of jitter can defer qualification by a full period. The note derives both the latest first qualifying handoff and the longest delay permitted by a fixed budget. It explains how the finite window of observations affects a distributed controller.

### Which Scan Costs More?

**Verifying WebAssembly Instruction Counts for Periodic Controllers**

Timur Tasci · Independent technical note · 24 December 2026 · Version 0.5.0

[Read the note](../output/pdf/clockwing-refinement.pdf) · [BibTeX](refinement-citation.bib) · [Interactive experiment](https://ox24.github.io/clockwing/studies.html#wasm) · [Lean model](../proofs/Clockwing.lean) · [Reproduction record](../research/results/paths.json)

The filter executes one extra instruction when it rejects a stale sample. This note connects the program to specific module bytes, explains how a state invariant removes infeasible paths and derives exact guest counts and conditional host budgets. A one-byte change to the deadline alters behavior while preserving the original instruction counts.

### Which Command Reaches the Device?

**Timing and Lost Writes in Periodic Control**

Timur Tasci · Independent technical note · 24 December 2026 · Version 0.6.0

[Read the note](../output/pdf/clockwing-latches.pdf) · [BibTeX](latch-citation.bib) · [Drop a write](https://ox24.github.io/clockwing/domain.html) · [Model](../proofs/Observation.lean) · [Data](../research/results/latches.json)

A working-counter error triggers a timely fallback. The write disappears and the register retains the previous command. This study bounds the latch offset, counts the losses that a device log cannot distinguish and proves how to use a fixed diagnostic alphabet. A checked application connects the direct WebAssembly file to five independently specified bit positions.

## Checking the evidence

Start in the repository root with the tools in the [build guide](../README.md#build-and-reproduce).

1. Run `python tools/build.py --verify` to replay the five original controllers, compare native and both WebAssembly backends and check the generated Lean files and both SMT queries per example. The direct Wasm checks include the [control-tree model](../docs/wasm.md) and the [file and transaction proof](../docs/refinement.md). Run `python tools/adversarial.py` to test corrupted instructions, contracts and timing claims.
2. Run `python research/study.py` to regenerate the timing grid and its independent enumeration. Run `python research/audit.py` to recompute the claims about the released grid and the three archived desktop traces.
3. Check `git diff --exit-code -- research/results`. The historical Windows traces are inputs. `python research/probe.py` takes new measurements in a separate directory. Variation is expected.
4. To refresh the figures, use Python 3.10+ and ReportLab 4.4.9. Run `python paper/figures.py`. The generated plots are vector PDFs. The manuscript also imports `scans.tex` and `desktop.tex`. All generated inputs are included for readers who only need to typeset the paper.

For the route note, after the build run `lean proofs/Cooling.lean`, `python research/routes.py --check` and `node tools/test_route.cjs`. See the [experiment record](../research/README.md#multi-rate-routes-in-version-020) and [symbolic checks](../validation/README.md) for reproduction details. The script `python paper/route_figures.py` checks the derived coordinates and both age distributions against the archived map before writing the three figures.

For the output guard, follow the [circuit instructions](../validation/README.md#checking-the-output-guard) after building. Run `python paper/guard_figures.py` with ReportLab 4.4.9 to regenerate two vector figures and the numerical table. The script checks all 362 rows, circuit verdicts, reference extrema and simulation totals against the published records.

Run `python research/timers.py --check` and `node tools/test_timer.cjs` after building both Wasm targets. Run `python paper/timer_figures.py` with ReportLab 4.4.9 to regenerate the two timer figures. The script checks the hashes against symbolic validation, compares all response bins with timestamp enumeration and checks the boundary witness.

For the WebAssembly note run `lake build`, `python tools/check_delivery.py --full` and `python research/paths.py --check` after the full build. Use the Python packages in [the validator instructions](../validation/README.md#reproduce-the-checks). Run `python paper/refinement_figures.py` to regenerate the two plots and `path_counts.tex`. The script checks the hashes against validation, the counts against the closed-form fees and the price plot against the numerical example.

For the device study, follow the [device reproduction guide](../research/README.md#device-latches-and-lost-writes-in-version-060). The command `python paper/latch_figures.py` checks the calendar, every mask histogram, the two-loss example, ARM trace totals and Rank hashes before regenerating three figures and `latch_counts.tex`.

## Typesetting

With an IEEEtran installation, newtx fonts and the packages listed at the top of [language.tex](language.tex), run these commands from a disposable copy of the paper directory.

```sh
pdflatex -no-shell-escape -halt-on-error language.tex
bibtex language
pdflatex -no-shell-escape -halt-on-error language.tex
pdflatex -no-shell-escape -halt-on-error language.tex
```

This builds `language.pdf`. The downloadable copy is `output/pdf/clockwing-language.pdf`. To build the earlier studies, replace `language` with `clockwing`, `routes`, `guard`, `timer`, `refinement` or `latches` in the four commands. Keep the BibTeX files and the figures directory together. The release copies live in `output/pdf` at the repository root, where the technical notes are named `clockwing-routes.pdf`, `clockwing-guard.pdf`, `clockwing-timer.pdf`, `clockwing-refinement.pdf` and `clockwing-latches.pdf`. Font, TeX and PDF metadata differences can change the bytes across systems.

## How to read the original phase study

- The phase window is exact under the stated event bounds and designated generation model. The instruction ceiling assumes a uniform per-instruction upper cost. There is no calibration of this cost from the desktop observations.
- The grid is a factorial design. Its counts depend on the chosen parameter levels. The experiment makes no estimate of success rates across real factories.
- The Windows observation is a falsification test of a particular timing profile. The study has no real-time kernel, physical network, field device or closed-loop plant.
- Lean checks the emitted obligations and several general lemmas. The direct Wasm file is checked against its register plan. Source lowering, model fidelity, native code generation, the runtime and physical timing assumptions remain part of the trust boundary.
- The paper uses the IEEE conference layout for readability. It has not been peer reviewed or accepted by a venue. It includes a disclosure of OpenAI Codex assistance. No safety certification is claimed.
