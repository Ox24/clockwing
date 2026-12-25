# Reproducing the Clockwing experiments

## Functions, deployment and independent review in version 0.8.10

[Paper](../output/pdf/clockwing-language.pdf) · [Language guide](../docs/functions.md) · [Proof scope](../docs/verification.md) · [Arrival model](../docs/events.md)

The studies compare the two source readers, check generated executables through faults and resets, test specification strength and analyze schedules under declared processor and network assumptions. The history experiments distinguish dependence on earlier inputs from elapsed time since those inputs were sampled.

| Study | Unit and method | Recorded result | Limit |
|---|---|---|---|
| [Source readers](results/frontends.json) | Hand-labelled source variants, passed independently as bytes to Rust and Lean | Both accept 245 and reject 322 | Agreement on finite examples cannot establish language equivalence |
| [Cases with data](results/variants.json) | 6 layouts × 6 match orders × 2 contracts | 663,552 rows agree with a separate decoder. Every one of 82,944 malformed calls returns an input fault and fallback. | Finite inputs for one type. Two invalid codes per scalar. |
| [Control flow](results/control.json) | 384 generated programs × 256 data arrays × 4 prior states, each with a setup call | All 786,432 calls agree, including 148,224 assertion failures | Checks a finite family of nested loops and transfers |
| [Size specialization](results/families.json) | Five algorithms at eight lengths, each compared with a fixed-size definition | All 40 module pairs are byte-identical, with matching costs and replies across 20,480 calls | Equivalence of the tested compilations only |
| [Array construction](results/maps.json) | Eight computations at four lengths, with `map` and indexed loops | All 32 module pairs match byte for byte. All 8,192 ordinary and 32,768 timed cases agree. | Four lengths and the stated data and fault distributions |
| [Module interfaces](results/modules.json) | All 16 × 16 pairs of two-input Boolean rules, with and without named scopes | All 256 pairs have identical guests. Exchanging imports changes 240 pairs. | Complete rule family with specific three-step histories and fault placements |
| [Counterexample replay](results/replay.json) | All 729 three-state, two-input tables × 6 single-edge errors | 3,618 matching executable tests and 756 unreachable failures without a file | Complete finite family. The Lean batch evaluates test cases. Selected violations have separate kernel proofs. |
| [Executables](results/programs.json) | 19 entry programs × 10,000 calls × 5 execution paths | All 950,000 statuses and 128-byte result images match the Python oracle | The paths share source and compiler logic. Calls include histories and deliberate faults. They are not independent statistical samples. |
| [Specification changes](results/contracts.json) | 16 sets of clauses, each observed at two scopes | Two determine the output, one also determines state | This mutation study uses one transition system |
| [Local timing and workspace](results/local.json) | 19 programs × 3 policies × 6 price sets × 27 combinations of limits | 2,736 accepted, 6,498 refused. All 228 native comparisons agreed. | Hypothetical costs and known instruction counts |
| [Event admission](results/events.json) | 7 service losses × 24 start budgets × 33 dispatch prices | 5,544 individually admissible cases, 1,778 accepted together | Grid coverage is neither an acceptance probability nor a measured timing distribution |
| [Mixed arrivals](results/mixed.json) | 1,000 periodic offsets, 7,169 traces and 67,404 releases | 894 admitted, 106 unresolved. All compared releases agree. | One workload and price set. The separate [miss](results/miss-review.json) uses larger dispatch costs. |

Use the [build instructions](../README.md#build-and-reproduce) and [validation environment](../validation/README.md) to prepare a release build, Wasmtime and the browser compiler. Run from the repository root.

```sh
python tools/programs.py --full
python research/frontends.py --check
python research/programs.py --check
python research/contracts.py --check --verify
node research/events.mjs --check
node research/mixed.mjs --check
python tools/test_mixed_review.py
node research/control.mjs --check
node research/families.mjs --check
node research/maps.mjs --check
node research/replay.mjs --check
node research/modules.mjs --check
python tools/test_modules.py
python tools/test_case_review.py
node research/values.mjs --check
node research/variants.mjs --check
python tools/test_projects.py --full
python tools/test_events_review.py
```

The first fourteen commands also support `--kit` in a native archive. Retain the Rust compiler for the native comparison. For the source-reader study, [the driver](frontends.py) labels acceptance of the checked source structure. A false user assertion can be well formed. Functional validity is a separate check. [The execution driver](programs.py) builds inputs and reference responses independently with integer formulas, state transitions and fixed byte packing. It calls generated Rust natively and runs direct and Rust-compiled WebAssembly on both V8 and Wasmtime. The cases include malformed values, invalid input, sequence errors, time reversal, late and stale responses, an exact deadline and recovery after a fault. The 190,000 expected responses include 176,213 successes and 13,787 faults. Digests bind the stimuli, expected output, source and direct guest.

For [FIFO arrivals](events.mjs), compare admission with independent arithmetic and replay 65,536 arrivals with both tie orders. A start at the 35,000 ns limit is admitted. Raising entry cost by 1 ns in that case makes the worst start too late. [The fixed review](results/events-review.json) checks the source, profiles, manifest, initialization and two actual modules. Its theorem quantifies over permitted arrival sequences. The test trace supplies regression evidence only.

## Ordered folds

[Five programs and explicit loops](folds.mjs) compare a typed accumulator with assignment to a mutable local of the same type. Each pair uses the same inputs, updates, contracts, entry and profile. [Recorded results](results/folds.json) include digests of the guest bytes and complete observations. From an extracted native kit, run both commands from the kit root.

```sh
python tools/test_folds.py --kit --full
node research/folds.mjs --kit --check
```

| Operation | Input set per form | Cases | Instructions | Response bound | Guest bytes |
|---|---|---:|---:|---:|---:|
| Decimal conversion | Four digits in 0 through 9 | 10,000 | 24 | 78 µs | 2,168 |
| First minimum | Four values from {−128, −1, 0, 1, 127} and prefix lengths 0 to 4 | 3,125 | 123 | 276 µs | 4,076 |
| Increment 128 times | Every unsigned byte | 256 | 135 | 300 µs | 9,831 |
| Signed endpoints | All pairs from −2 through 2, including reversed intervals | 25 | 32 | 94 µs | 2,009 |
| Guarded call | Four values from {−1, 0, 1} and prefix lengths 0 to 4 | 405 | 46 | 122 µs | 2,375 |

Each form receives 13,811 cases. Of the 405 guarded inputs, 194 select at least one negative element. Including both forms, this gives 27,234 valid calls and 388 expected assertion failures. Two extra calls per program exercise publication exactly at the declared deadline and one microsecond late. The 27,642 timed calls include these ten boundary successes and ten late completions. We compare fault codes, inputs and all 128 output bytes. Untimed checks compare the valid values against a separate oracle. The minimum uses a search for the first occurrence of the smallest selected cost. Decimal conversion uses an independent numeric input rendered as four characters.

In all five pairs, the compiler emitted identical WebAssembly. Both forms use a 1,280-byte workspace and one fixed 64 KiB memory page. Neither observation establishes equivalence of arbitrary rewrites. The native and browser compilers and [Lean evaluator](../tools/ReadFolds.lean) check the exact response deadline and the one-microsecond reduction on ten programs, and refuse 13 malformed or unsafe variants. The response bounds depend on [local.host](../profiles/local.host).

The independent Lean evaluator uses fresh parses and binary encodings. For the three [packaged applications](../projects/fold), the [proof driver](../tools/test_folds.py) also checks the actual binaries with the kernel. A separate [application proof](../projects/fold/Meaning.lean.inc) recovers all input digits and proves the 128-step increment. Changing the comparison in the first minimum from strict to non-strict makes the second occurrence of −1 replace the first. The saved call fails its postcondition at instruction 122. The reviewer rejects that counterexample on the unmodified source.

## Scoped restart, recovery and delivery

The [four programs](../docs/recovery.md) use the ordinary compiler, browser engine and independent proof reader. The [test driver](../tools/test_recovery.py) rechecks their local costs, tests each deadline at equality and one microsecond below it, verifies three external specifications and independently reviews all four WebAssembly files. The [sender](../projects/recovery/transmit.cw) and [receiver](../projects/recovery/receive.cw) form one grouped proof. The [decoder](../projects/decoder) and its encoder form another.

```sh
python tools/test_recovery.py --kit --full
node research/decoder.mjs --kit --check
node research/recovery.mjs --kit --check
node research/mailbox-recovery.mjs --kit --check
```

Omit `--kit` in a built checkout. The three Node studies run locally. Use `--write` in a checkout only to replace a result after reviewing a change.

### Interrupted numbers

The [codec study](decoder.mjs) compares the native simulator, browser compiler and generated WebAssembly on 65,536 encodes and 180,096 decodes. It checks all 128 output bytes and compares the frame with a separate arithmetic construction. A second enumeration in V8 covers 4,210,816 terminal strings. There are 128 one-byte strings, 128 × 128 strings ending on the second byte and 128 × 128 × 256 candidates reaching a third. The decoder accepts 65,536, rejects 16,512 as overlong and rejects 4,128,768 as overflow. The [record](results/decoder.json) also includes 16,512 interrupted prefixes. This second check inspects the full eight-byte token including its padding across 16,859,521 byte calls. Each interrupted prefix is followed by a first marker and 42. The [Lean proof](../projects/decoder/RoundTrip.lean.inc) permits every next value.

### A discontinuity in a sequence

The [state machine comparison](recovery.mjs) checks the sender, receiver and nested state on 158,985 calls. It compares all 128 input and output bytes, status and guest bytes where applicable. For the receiver it tries every pair of eight-bit serials. Of 65,536 pairs, 256 are equally distant in both directions. The receiver enters a hold state on those pairs.

[One thousand scripts](results/recovery.json) vary releases 3, 4 and 5 of a ten-release stream. Each choice is an ordinary packet, missing packet, skipped invocation, repeat, reordered packet, fresh start, half-range jump, invalid input, wrong sequence ID or late gate. Earlier samples can be selected only from the current epoch. The last two messages are a trusted start at 8 and its successor at 9. There is no random sampling. For each of 4,229 observed differences, compare the two source indices and actual source values. Measured from release 5, the first subsequent difference appears after one period in 188 scripts, two in 691 and four in 121. At 310 µs charged response that last case gives 4,310 µs in the simulated schedule.

As negative controls, remove the restart clause, then remove the postcondition as well. A gap from 17 to 19 with samples 10 and 250 now leads first to a failed postcondition and then to a spurious difference of 240. A [two-call witness](../projects/recovery/gap.cwt) is checked independently. The [receiver proof](../projects/recovery/Receiver.lean.inc) also distinguishes the observed modulo difference from true progress of the sender.

### Two timely deliveries

The [mailbox comparison](mailbox-recovery.mjs) selects the greatest arrived source index at a read. For each of 1,000 phase values, it crosses two possible sender clock errors, two responses and two transport delays for each of two generations with two receiver clock errors and two wake delays. These 256,000 vertex cases give 29,072 reads too early, 226,528 of the intended message and 400 of the following one. Exactly 736 offsets pass every vertex. The [general proof](../projects/recovery/Link.lean.inc) handles all intermediate delays and later source generations, including omissions.

At the lower admissible offset, 244 µs, three arrivals with eight choices each and two reads with four choices each give 8,192 combinations. Direct WebAssembly supplies the sender frames. In each trial the receiver is put in hold, then receives the selected pair. The two samples are 81 and 3. Every pair yields a start with no change followed by −78. The [results](results/mailbox-recovery.json) include 32,771 guest calls and the response and age limits. The disruption study uses phase zero. The mailbox study uses a 244 µs receiver offset. The guests differ at one byte in their data segment. A separate negative test checks that the reviewer rejects a substituted phase-zero binary. The vertices vary mailbox availability independently of the functional execution. A vertex at zero service is part of the mathematical rectangle, with no claim that a real processor takes zero time.

Under the stated service bounds, a trusted marker and its successor suffice for recovery within 2,320 µs. The oldest sample is at most 1,564 µs old. Under unbounded loss there is no such guarantee. The [model and time origins](../projects/recovery) distinguish this conditional theorem from a script with a later restart and from a single entry deadline.

## Checking proofs across projects

The [Wire projects](../projects/wire) share a decoder for 16-bit integers. [Transfer](../proofs/Reuse.lean) and [coverage](../proofs/GroupReview.lean) are kernel theorems. The [fixed review](../tools/ReviewGroup.lean) checks an ordered assignment from source alone. The tests prove the pixel packing and modular difference specifications, then check both delivered guests independently. The [browser comparison](https://ox24.github.io/clockwing/proofs.html) adds seven reproducible archives.

```sh
python tools/test_group.py --kit --full
node research/reuse.mjs --kit --check
python research/groups.py --kit --check
```

### Sensitivity to edits

[The generator](reuse.mjs) crosses nine binary edits of one reference program. They affect an unused constant, helper body, postcondition, family size, import alias, operand order, entry calculation, release declaration and source layout. The 512 combinations include the unmodified source. A reference rule based on the edit positions predicts how many helpers may receive an assignment. The native and browser compilers must agree on every row in both modes. A [separate Lean evaluator](../tools/ReadReuse.lean) reads both texts, checks each proposed transfer, counts images equal by name and content and compares every delivered file with a new encoding. It also tries to transfer the entry. All 512 attempts fail.

The [results](results/reuse.json) show 120 assigned proofs across 32 pairs. Of 896 equal helper images, 776 had to be checked afresh. For 12 of 16 equal binaries the policy allowed no transfers. For 28 of 496 changed binaries the policy allowed at least one. These counts apply to this generated family. They do not measure the likelihood of an edit in existing software. The experiment evaluates eligibility and implementation agreement. The kernel proves the general rule separately.

The second program in each pair receives the 256 vectors `[255-x, x]`. In each batch of sixteen, the fifteenth publication is late by 1 µs and the sixteenth input invalid. The other fourteen finish exactly on the deadline. The arithmetic reference, native simulator and V8 guest agreed on all 131,072 calls, including 8,192 late responses and 8,192 invalid inputs. The record includes separate digests of the source proposals and the output observations.

### Paired full checks

[The driver](groups.py) runs six pairs of verifications on the same display and counter projects. Before timing it generates both proposals and checks that the proof preludes agree. Each command launches a new compiler, solver processes and one Lean process. The order alternates within pairs. Timings use a monotonic wall clock and include process startup and proof construction. Other builds and proof checks shared the Windows host. We report the individual observations and medians without a speedup claim. Verification time is unrelated to the deadline of a running program.

The [0.8.8 record](results/group-trials.json) includes exact source digests, proof sizes, the number of fresh safety obligations, all twelve elapsed times and paired differences. `--check` regenerates [the current proof sizes and assignment](results/group-work.json) and checks the historical arithmetic and input digests. Wall times remain associated with the version that produced them. The application proofs and comparison with all checks enabled are in `tools/test_group.py --kit --full`. To repeat the measurement on your machine, give a new filename.

```sh
python research/groups.py --kit --measure my-trials.json
```

For the additional kernel rejection tests, run `lake build` followed by `lake env lean --tstack=65536 -j1 tools/CheckReuse.lean`. The original source checkout also supplies `node tools/test_proofs_page.cjs` and `python tools/test_proofs_download.py --full`. Run those after building the site with Playwright available.

## Sharing pure calculations

The [study](sharing.mjs) compares 88 pairs of programs. For each of eight expressions we generate eleven calling patterns. The two sources in a pair differ only in the `shared` modifier. Every program runs on all 25 pairs of integers from −2 through 2 with both settings of a Boolean guard. A separate mathematical function supplies expected values. Two assertions expose changes in guard handling and in the location of later failures.

The [records](results/sharing.json) give the original and retained counts, guest digests and first failures per pair. Of 2,722 requests, 2,373 remain. For 48 pairs the instruction count fell. For the other 40 the binary remained identical. Repeated inputs through two aliases can share work. Two independent definitions with identical bodies cannot. In the changed-literal group a helper receives 2 and also compares against 2. That saves a literal inside the call, even though its arguments differ from the first call.

With the example profile, an 80 µs deadline admits at most 25 retained instructions. The ordinary variants meet this bound in 20 cases and the shared variants in 40. This is a separate admission check. The runs use a 1,000 µs deadline so both implementations can execute. A pair whose contract is false on some inputs still needs a correction before deployment. Timing admission alone does not establish conformance.

The Lean reader checked every assignment against the original instructions on 4,400 paired inputs. For 392 of these inputs the computation failed an assertion. In 176 cases the register reporting the first failure moved. All 176 changes agree with the reported register assignment. Across both variants the guest comparison covered 35,200 calls. We observed 16,032 successes, 8,800 invalid inputs, 2,352 assertion faults and 8,016 late calls. An assertion that fails before the handoff takes precedence over lateness. The reference guest model and the native and browser compilers agreed with the oracle. These are finite evaluations.

The [detector](../projects/pulse) and the larger overlapping-window program have separate kernel-checked proofs. The detector also has a mathematical specification over the full signed byte domain. The [verification guide](../docs/sharing.md) explains the distinction between an assignment, a computation proof and a file-specific timing claim.

```sh
node research/sharing.mjs --kit --check
python tools/test_sharing.py --kit --full
```

Omit `--kit` in a built checkout. The first command also checks [both expansion limits](../docs/sharing.md#larger-programs-and-limits-of-the-evidence) on one accepted source and two rejected sources. The 256 extra byte inputs to that separate test are excluded from the paired study and its digest. The first command checks the full observation digest. The second includes the 248-instruction example and takes longer than the small programs.

## State invariants and reachability

The [state study](invariants.mjs) generates all 729 total transition functions on three states and one Boolean input. It applies the four predicates on state that include the initial value zero. Of the 2,916 programs, 1,098 satisfy the one-step induction test, 1,728 have a reachable violation, and 90 satisfy the predicate on every reachable state despite failing induction. An independent enumeration in the [figure generator](../paper/language_figures.py) reconstructs the counts. The [study record](results/invariants.json) also classifies 58,320 calls on decoded guests running in V8.

```sh
node research/invariants.mjs --kit --check
python tools/test_invariants.py --kit
```

Omit `--kit` in a checkout after building the release compiler, the browser engine and the Lean project. The first command compares the two readings of the programs, the finite verdicts, replay locations and guest encodings. It runs the Lean evaluator on the finite cases. The second command checks the general proofs and specific applications with the kernel. It also checks that the reviewer rejects a changed guest, a host with insufficient time, a false seed and mismatched predicates. It can take several minutes. No hardware runs are involved.

The [rolling sum](../projects/rolling) tests a different property. All four of the most recent bytes contribute, even though a cycle through the total defeats the structural history check. The separate [behavioral proof](../projects/rolling/Behavior.lean.inc) relates the actual program to a recomputation on arbitrary byte sequences.

## History and sample age

The [history study](retention.mjs) independently chooses two state updates and one result expression from nine Boolean expressions. For each of 729 programs it enumerates all four prior memories and every argument suffix of lengths one, two and three. It computes the exact result sets with a truth table, checks browser and native decisions and runs 2,916 guest variants. An independent [Lean evaluator](../tools/ReadRetention.lean) compares reader decisions and accepted encodings. These bulk evaluations are tests. The general [theorem](../proofs/Retention.lean) is checked separately by the Lean kernel.

| Earlier calls | True | Established | Valid but refused | Established before the equal-operand rule |
|---:|---:|---:|---:|---:|
| 0 | 243 | 243 | 0 | 162 |
| 1 | 377 | 369 | 8 | 260 |
| 2 | 430 | 417 | 13 | 304 |

Across 2,187 declarations the checker established 1,029 of 1,050 true claims. No false claim passed. Comparing a register with itself can eliminate a false dependency. The rule recovered 303 claims. The 21 conservative refusals involve equal updates in 17 cases and complementary updates in four. Each input and update rule appears in the record. The guests completed 69,984 successful calls and 23,328 fault resets. [Full record](results/retention.json).

The [lineage study](lineage.mjs) uses a chronological event simulation independent of the route replay. It checks all 128 output bytes and every fault status in 73,450 jobs over 522 traces, including 256 older-byte values and 256 message-loss patterns. Of those jobs, 58,662 succeed, 9,337 detect invalid input and 5,451 detect a sequence error. The receiver exhibits both the 978 µs current-sample bound and the 1,978 µs older-sample bound. The [record](results/lineage.json) distinguishes the 74 traces also compared with the native command. The experiment is deterministic. Its counts are not loss probabilities or wall-clock measurements.

Run in a trusted native kit. Substitute `.\clockwing.exe` for `./clockwing` on Windows.

```sh
node research/retention.mjs --kit --check
node research/lineage.mjs --kit --check
python tools/test_retention.py --kit
python tools/trend.py --kit --verify
python projects/trend/check.py --cli ./clockwing --proof
python tools/review_system.py projects/trend/shared.cws projects/trend/generated --compare research/results/trend-review.json
```

The project proof relates the supplied source files to a concrete pair of different decisions under the same newest input. An altered threshold passes its own contract and fails the original external requirement. The [processor review](results/trend-review.json) concerns a second deployment with periodic reservations. The communication theorem does not compose these two host models.

## Mixed periodic and sporadic releases

The [calendar simulator](mixed.mjs) independently computes available service and schedules two phased tasks with an event source. For each of 1,000 offsets it checks the per-job response rule against the browser compiler. The start constraint admits the inclusive interval from 54 through 947 µs. At twelve admitted offsets, some interference remains but the earlier job cannot still require its full charge. The remaining 106 offsets have no guarantee under this rule.

For each admitted offset we replay eight histories. Sixteen additional histories vary dispatch and service, and one sparse history crosses the exact integer limit of JavaScript numbers. The 67,404 releases include 3,576 ties. We observe 1,776 responses equal to the corresponding bound and 280 jobs with zero dispatch and service. The maximum number of unfinished jobs is two, below the proved capacity of three. The native CLI also checks 24 traces. The [record](results/mixed.json) includes a digest over the comparison.

The [admission proof](results/mixed-review.json) covers all permitted prefixes under the model. Periodic completeness is an explicit premise when claiming delivery of every due job. In the [separate counterexample](results/miss-review.json), dispatch alone can take 200,002 ns for two releases at time zero. Even zero service would leave the second handoff after its 200,000 ns deadline. The [review tests](../tools/test_mixed_review.py) exercise both proof directions and changed evidence. See [the derivation](../docs/mixed.md) for what the checks assume.

## Public names and private state

[Experiment](modules.mjs) · [Results and digests](results/modules.json) · [Independent encoding](../tools/ReadModules.lean) · [Source and proof tests](../tools/test_modules.py)

Each component takes a Boolean input, saves it and returns a function of its previous and current bit. Four input combinations give 16 possible truth tables. Pairing two components produces 256 ordered choices. They intentionally share the same private helper name and exported function name. For each pair the script builds one source with ordinary top-level functions and a second with two modules, aliases and independent `step` instances. Both have the same entry. A third version exchanges the imports.

The first two versions each make 192 functional calls, concatenating all 64 length-three sequences over a pair of input bits. State carries across groups. The timed experiment makes four calls per group. It supplies the three valid pairs with an exact-deadline commit on the third call, then an invalid input or a late publication attempt. A fault must return the fallback and reset both histories before the next group. A separate table lookup predicts each bit without interpreting Clockwing expressions. The driver checks the CLI and browser compiler against that prediction, then compares the status and both 128-byte images to the executed guest.

The 512 sources produced 98,304 functional calls and 131,072 timed calls. These include 32,768 completions at the deadline, 16,384 invalid input faults and 16,384 late outputs. All 256 pairs matched byte for byte. The independent Lean reader compiled and encoded all 512 programs from their original bytes and produced the same guests. This batch runs Lean as an evaluator. The [source theorem](../proofs/Interfaces.lean) and client proofs run separately in the kernel.

Each unequal pair of tables differs on some previous and current bit. A two-step prefix can supply that combination on the left input. Exchanging the imports therefore changes a reply for exactly 16 × 15 = 240 pairs. The other 16 are indistinguishable by this observation. The mutant check compares browser evaluation against the independently exchanged tables. It adds no rows to the totals above. The study covers all such tables, with a specific family of tests and fault placements. It establishes no general theorem about equivalence of arbitrary refactorings.

The [signed-byte client](../projects/features/) has a distinct specification for each public result. Its range checks pass even in an implementation that loses a later change after two equal initial samples. A tenth test, a universal proof of the correct client and a proof of failure of the mutant address that gap.

## From a counterexample to a test

[Reproduce the study](replay.mjs) · [Counts and digest](results/replay.json) · [Independent test reader](../tools/ReadCases.lean) · [Proof and exercises](../projects/window)

A universal contract includes states that initialization may exclude. The test writer has to decide whether it can produce a real call history for the selected state. Use three states, two Boolean inputs, initial state zero and every deterministic transition table. Each table has six entries. For each of the 729 tables, six programs return an incorrect value on exactly one chosen edge. The postcondition requires the return value to equal the new state. The wrong result, 3, is a legal return value but never a state.

An independent oracle tries all seven words of length zero through two, then appends the chosen final bit. Every shortest path to a state is simple. In a graph of three states that requires at most two edges, so a failed search here establishes unreachability. On a shortest path to the failing edge's source, no earlier call can have started there. All prefix calls therefore succeed. The oracle enumerates 30,618 prefixes across the 4,374 programs.

| Calls including the failure | Programs | Expected export |
|---|---:|---|
| 1 | 1,458 | A single call from initialization |
| 2 | 1,620 | One successful setup call |
| 3 | 540 | Two successful setup calls |
| No path | 756 | No file |

The Rust executable and browser compiler agree on the diagnostic and produce identical saved tests. Each exported sequence matches the first shortest word in the enumeration. The browser reruns all 3,618 tests, observes the postcondition failure and passes each after repair. Flipping the final bit also makes each sequence pass on the defective source. Dropping the first call makes all 2,160 nontrivial histories pass. These controls check that the tests isolate the relevant transition.

The Lean reader evaluates each source and either the generated test or, for unreachable cases, just the selected final argument at the seed. It returns the same instruction for all exported tests and no failure on the 756 one-call controls. This batch uses ordinary evaluation. The graph argument establishes the negative cases. The separate [reviewer tests](../tools/test_case_review.py) check kernel proofs for selected examples and reject altered claims. The table gives exhaustive counts for this family only. It gives no estimate of success on larger programs or arbitrary user code.

## Arrays and edit distance

[The array experiment](maps.mjs) generates paired functions for scaling, Boolean flags, nested pairs, record fields, optional quotients, enum payloads, reversed indices and changes since the previous call. Each concrete size from one to four gets a `map` and a loop implementation. Per program, 128 ordinary calls compare a JavaScript oracle with the source interpreter and the lowered program through both the browser and the CLI. Another 512 calls exercise the direct guest against expected input bytes, status and all 128 output bytes. Each 32-call group includes an invalid frame, a handoff exactly at the deadline and a late attempt. This gives 2,048 deliberately faulted calls. The [record](results/maps.json) includes the instruction count, argument and result sizes, state, response and guest digest for both members of every pair. Compare exact equality at the calculated deadline with refusal one microsecond below it. Byte identity is an observation about these pairs. The [ordered traversal proof](../proofs/Maps.lean) addresses a different question about every accepted expansion.

The edit-distance reference in [programs.py](programs.py) enumerates pairs of equally sized subsets of positions in two words. With `k` paired positions the gaps cost `6 - 2*k`. Add the number of differing pairs and minimize over all 20 choices. This computes a cost independently of the program’s recurrence. The first 203 calls use one representative per equality pattern of six bytes. They exercise every pattern of equalities without requiring every concrete assignment of 48 bits. The [Lean proof](../programs/Edit.lean.inc) separately covers all byte assignments, including ones outside the tests.

## Local timing and workspace

Run `node research/local.mjs --check` after the build or add `--kit` in a native archive. The [driver](local.mjs) counts the instructions in the original listing for each of the 19 deployed programs. It keeps the function body and fallback unchanged. It substitutes three entry policies and six hypothetical price sets, including zero delay and a delay larger than the processing cost.

For each of those 342 groups, let C include preparation, all charged instructions and final handoff. J is the delay before work starts. Set the deadline to `J + C`. For a periodic local snapshot set the age limit to C. For a call or sporadic handler set it to `J + C`. Set the workspace to 1,280 bytes. Vary each of these three limits independently by −1, 0 or +1 in its unit. The period or minimum separation, when present, equals the chosen deadline.

Exactly eight of the 27 combinations in each group should pass. The WebAssembly compiler agreed in all 9,234 cases. The native CLI produced the same reports at equality and at each isolated one-unit violation for the standard profile, 228 comparisons. Separate controls reject 228 intervals shorter than the deadline and 76 valid profiles with one very large charge that makes the response too long. The [record](results/local.json) binds the source and main grid decisions. The arithmetic comparison uses a compiler-produced listing, so it cannot independently establish the instruction count or validate hardware prices. The [Lean proof](../proofs/LocalBounds.lean) covers the host predicate for any admitted image under the stated local setup.

## Constant evaluation

In [the native tests](../tests/constants.rs), each of five binary operators takes all pairs of 16 signed operands, including both endpoints of the 32-bit range and values around the multiplication overflow threshold. The expected value comes from 64-bit arithmetic with a separate range and divisor check. The same 1,280 combinations appear in initializers and interval types. Additional cases distinguish overflow in a subexpression from a valid final result. [The Lean proof](../proofs/Constants.lean) treats arbitrary integer expression trees.

The [reader comparison](frontends.py) labels constants declared before and after a function in different ways. This matters when an earlier function is called from a position where a new global name has become visible. Both implementations originally accepted a forward reference in a body. The regression cases now check this rule explicitly because agreement alone missed the error.

For the [buffer parser](../programs/segments.cw), the four lengths take all combinations of eight values. The test tries every index and seven choices of available bytes for each length vector. These 114,688 checks target the boundary between a valid empty span and incomplete input. The per-program execution table reports a separate 10,000 rows for this entry.

## Size specialization

[The driver](families.mjs) generates a dot product, a centering operation with a helper, a first-match search, a variable-length prefix sum and a pair of stateful difference operators. For each of eight buffer sizes it generates a program with one size parameter per function and another with concrete sizes throughout. Both versions use the same algorithm. The native and browser compilers must agree on each signature listing and direct WebAssembly file. For each pair we require identical guest bytes, operation counts, persistent cells, argument and result sizes, response bounds and simulation frames. At the example host prices the response bound must be admitted at equality and refused one microsecond below it.

Each program takes 256 calls including four invalid frames and four late gates, with recovery after each. A separate JavaScript implementation provides the expected input, status and all output bytes. The browser executes the direct WebAssembly. Both front ends produce the same simulated frames. All 40 pairs passed across 20,480 calls including 640 injected faults. The stateful operators used 2 to 16 persistent scalar cells. Their modelled bounds ranged from 50 to 190 µs. Byte identity rules out a runtime cost difference for these direct module pairs on an identical execution path. It says nothing about compilation cost or programs beyond the comparison.

[The coverage proof](../proofs/Families.lean) is independent of this experiment. For every size named by a declaration, it connects the parsed document and a successful library proof to a checked function with that size. The deployment proof is narrower. A failure at an unused size prevents library verification even if a different entry can be delivered.

## Source execution and compiled control flow

Run `node research/control.mjs --check` after the native and WebAssembly builds. Add `--kit` in a native distribution. [The generator](control.mjs) combines two loop kinds at two levels, 24 ordered selections of three different transfers and two first branches with and without an `else`. The available transfers are `break`, `continue`, `return` and an intentional assertion failure. Each of the 192 configurations has two programs. One uses integer symbols 0–3 in a chain of conditionals. The other uses a four-variant enum in an exhaustive `match` with the labels in a different order. The latter combines the constant increments preceding each transfer. Both take four symbols and a new state value. For each array and each prior state a successful setup call writes that state. Its own result also depends on the state left by the preceding call. The seed of the examined call is a deterministic function of the array and prior state. We do not enumerate a separate seed dimension.

A reference algorithm in JavaScript walks two rows of data and records the transfers, expected result, fault and next state. For all 786,432 calls, the native CLI and browser compiler emit identical source traces. Each also checks the [direct interpretation](../src/compiler/functions/interpret/) against compiled register execution. The driver compares the ordered transfers and commits or resets with its reference and executes the emitted WebAssembly against all 128 expected result bytes and status. The 148,224 deliberate faults exercise rollback. The two families have identical digests for the ordered replies. The `if` programs contain 129 to 228 instructions, the `match` programs 113 to 175. These ranges describe these translations, including the combined increments. [The record](results/control.json) includes digests of the programs, traces and replies. The browser and native tools share a Rust implementation. This experiment supplies test evidence for control-flow translation, separate from the theorems over particular expansions.

## Values, stored assignments and optional payloads

Run `node research/values.mjs --check` after the native and WebAssembly builds. For a native distribution add `--kit`. With a trusted Lean installation, `lake build` and `lake env lean tools/TestProjection.lean` check the [structural proof](../proofs/Projection.lean) and negative controls. The [independent review tests](../tools/test_contract_review.py) check selected concrete claims in both modes.

The [value experiment](values.mjs) generates 28 programs with Boolean values, up to seven nested option types, fixed arrays, records and private state. Four clauses constrain only the outer tag of an otherwise free return. Five variants omit the next-state clause. The separate oracle decodes every representation to nested values in JavaScript. It compares all 242,500 pairs across 1,522 contexts against the browser checker, including the implementation row and all exclusions. The native CLI checks the endpoint tables, and both enumerators and Z3 check every classification.

Of 43,852 permitted assignments, multiple encodings can represent one answer. Exactly 24 programs determine the source result and 19 determine the complete source transition. Only three and two respectively determine every stored component. These are counts over designed cases. They do not estimate how often programmers write imprecise specifications. See [the record](results/values.json) and [the observation rule](../docs/contracts.md#optional-values-and-their-representation).

## Cases with data

Run `node research/variants.mjs --check` or add `--kit` in the release. [The generator](variants.mjs) crosses six declaration orders with six orders of match arms. A three-way choice has an empty case, a case with an optional Boolean and a case with a pair of Booleans. The entire value can itself be absent. A function rebuilds the input using the active fields. One contract requires equality. A weaker version only specifies the kind of reply. A separate decoder uses the declaration order to assign tags and offsets. It predicts 96 legal encodings, nine distinct values, the canonical encoding produced by this particular reconstruction algorithm and the effect of each contract.

The nine classes have sizes 48, 16, 8, 4, 4, 4, 4, 4 and 4. For equality the sum of squares is 2,720. The weaker contract merges classes with the same outer case for a total of 3,072 permitted pairs. The browser compiler and independent decoder agree on every candidate in all 72 programs. The native CLI checks the first and last tables of each program. The native and browser enumerators and Z3 agree on every uniqueness question. Each strong contract determines the reply and each weaker one allows a different reply. None determines every stored field. See the [row counts and digests](results/variants.json).

For each program, the native CLI and browser produce identical WebAssembly bytes. The guest matches all expected output bytes on 6,912 in-range calls. On 6,264 of them it changes an unused field while preserving the source value. For each of the six input fields the driver also tries two invalid encodings, including for fields the active case does not use. All 82,944 return the input fault and prescribed fallback. The check covers every in-range input for these programs. It does not cover every invalid 32-bit value, compiler transformation or target engine.

## Contract determinacy

Run `python research/contracts.py --check --verify` after building the release compiler and browser module. In an extracted native kit add `--kit`. The study needs Python 3.11+, Node 20+, Z3 4.15.3 and Lean 4.19.0. Omit `--verify` to replay the experiment without the Lean batch. Use `python tools/test_contract_review.py` in the source checkout for independent review tests.

The [experiment](contracts.py) deletes every subset of the four postconditions from [one program](../paper/examples/complete.cw), leaving the implementation unchanged. The [browser driver](relations.mjs) computes every candidate result, including which clause first excludes it. Python compares all 21,248 rows with a separate three-interval model. Each variant gives 332 contexts and four assignments per context. The three temperature bands contain 122, 192 and 18 contexts. If the selected temperature clauses cover `m` contexts, the output has `664 − m` choices summed across contexts. Omitting the memory clause doubles the permitted assignments.

The two observation scopes yield 32 classifications. The native and browser enumerators and Z3 agree on all of them. Two subsets fix the output and only one also fixes the next state. For each, Lean checks the exact source, a permitted initialization, conformance and a witness or an agreement theorem. A 33rd proof concerns an implementation that turns on one degree early and reuses its own expression in its specification. It has a unique result despite violating the intended behavior at 64. See the [full record](results/contracts.json) and [proof boundary](../docs/contracts.md).

## Language and hard deadlines in version 0.7.0

[Main paper](../output/pdf/clockwing-language.pdf) · [Source](../paper/language.tex) · [Program proofs](../docs/origin.md) · [Deployment model](../docs/systems.md)

The language evaluation asks three questions. Can nested components own disjoint state and enforce their caller contracts? Can a reviewer establish what the delivered WebAssembly implements from the original files? Can every job, including a rejected input, complete by its deadline under a bounded processor service model?

Use the versions below. After `python tools/build.py --verify` run

```sh
python research/language.py --check
node research/blocks.mjs --check
python research/origins.py --check
python validation/check.py --blocks --compare research/results/blocks-validation.json
python tools/review_system.py systems/control.cws dist/systems/control --compare research/results/system-review.json
python tools/review_system.py systems/strict.cws dist/systems/strict --compare research/results/strict-review.json
python tools/review_system.py systems/complete.cws dist/systems/complete --compare research/results/complete-review.json
node research/system.mjs --check
python paper/language_figures.py
```

The validation step uses [the separate validator environment](../validation/README.md). The figure step uses ReportLab. In a release kit add `--kit` to the four scripts under `research/` and replace `dist/systems/` by `systems/generated/` for the fixed reviews. Run `python tools/systems.py --kit --verify` for the standalone system proofs including the constructive counterexample.

| Record | Method and result |
|---|---|
| [Language examples](results/language.json) | Replay four programs, the original interlock history, two incorrect properties and two deadline edits. Finite exploration explicitly stops at the limit for Stereo. |
| [Block oracles](results/blocks.json) | Compare native Rust, Rust WebAssembly and direct WebAssembly against independent reference outputs over 100,504 jobs. Cases include all 4,096 four-release Merge input words, all 14,641 four-offset Pair words, two alternating offset patterns over every four-step two-channel input, signed peaks, restart and fault paths. |
| [Independent file reviews](results/origins.json) | Fourteen source/profile/guest triples pass the same fixed Lean statement and initial feasibility check. [Block validation](results/blocks-validation.json) records the Z3 data-path results. |
| [Control](results/system-review.json), [Strict](results/strict-review.json), [stronger contract](results/complete-review.json) | Independent checks read the manifest, original files and numbered guests. Supplied proof scripts and schedule reports are ignored. |
| [Service replay](results/deadlines.json) | An event calendar drives actual guest calls for 20,000 boundary cases and 105,000 jobs on the three-task deployment. All three response maxima attain the model bounds. The single-cost change produces 2,000 late responses for the aged input and none for the fresh input in this finite family. |

The availability contract requires a minimum in **every sliding window**. The simulation visits one periodic interruption shape at each possible offset. Its frequency counts do not estimate operational failure rates. The proof quantifies over all admissible service streams. [The counterexample](../systems/Boundary.lean.inc) constructs a legal late response on the exact guest via the same execution relation used by the positive theorem. A real processor must justify its own cost and service assumptions.

For positive and negative controls run `python tools/test_review.py`, `python tools/test_system_review.py`, `python tools/test_bundle.py` and `python tools/test_project.py` in the built checkout. These include swapped binaries, changed profiles, bad proof logs, a one-byte memory deficit, colliding tasks, the extra nanosecond on the publication path and round trips from the browser to the native checker.

## Earlier studies

The original grid asks how often a local deadline check misses a communication constraint in a specified synthetic design, and which of those conflicts a phase change can resolve. A separate engineering test compares generated implementations. No field measurements, human subjects or private datasets enter the grid.

## Environment

The reference run used Rust 1.90.0, Lean 4.19.0, Z3 4.15.3, Python 3.12 and Node 24 on Windows x86-64. The Rust workspace has no third-party crates. Install Rust's `wasm32-unknown-unknown` target, make `lean` and `z3` available on PATH, then run at the repository root with Python assertions enabled.

```sh
cargo test --workspace --locked
cargo clippy --workspace --all-targets -- -D warnings
lean proofs/IR.lean
lean proofs/Rules.lean
lean proofs/Wasm.lean
python tools/build.py --verify
python tools/adversarial.py
python research/study.py
python research/audit.py
git diff --exit-code -- research/results site/examples.json
```

The build script uses ordinary executables. No driver, real-time privileges or network service is required after toolchain installation. It writes generated artifacts to `dist` and an editor compiler to `site/compiler.wasm`. The source of all profiles and traces is in this repo. Use UTF-8. Binaries may differ across platforms.

## Timing design

The compiled diverter costs 17 instructions. Freeze that program, its 180 µs deadline, phase 180 µs, 10 µs fixed work, 10 µs publication, eye epoch 0 and delivery interval [42,100], and axis minimum delay 65. Cross these factors exactly once in the stated order.

| Factor | Values |
|---|---|
| Period | 250, 1000 |
| Maximum age | 240, 360, 420, 1200 |
| Dispatch jitter | 0, 20, 60, 120 |
| Time per instruction | 1, 2, 4, 8 |
| Axis epoch | −160, −80, −40, 0, 40 |
| Axis latest delivery | 100, 160, 220, 280 |
| Clock error radius | 0, 15, 40 |

[grid.rs](../examples/grid.rs) evaluates the Rust analyzer. [study.py](study.py) independently enumerates every possible integer phase, evaluates event inequalities at their adverse endpoints and checks the admission flags, phase band, first maximizer, margin and instruction ceiling. It also checks factorial coverage and regenerates the line simulation. [A smaller Rust test](../tests/timing.rs) enumerates intermediate event times and equality cases. The Python oracle shares the stated event model. Agreement cannot establish that the model describes a given plant.

| Outcome | Configurations |
|---|---:|
| Full factorial design | 7,680 |
| Local response within deadline | 6,240 |
| All conditions at the configured phase | 1,561 |
| All conditions at some phase | 2,962 |
| Recovered by phase change | 1,401 |
| Local pass with no usable phase | 3,278 |
| Usable phase around two fixed peers | 1,809 |

The final comparison inserts the consumer into a calendar with two fixed reservations. A thermal controller occupies [150,208) every 10,000 µs, and a filter occupies [330,384) every 500 µs. The independent Python implementation marks busy ticks over two calendar periods, then checks every phase and the next busy tick across a common period. In the CSV, −1 denotes no placement for the 17-instruction task. The lane ceiling is recorded only for admitted candidates and uses zero as a sentinel otherwise.

The grid weights its factors uniformly by design. Counts describe the chosen levels. They are neither field failure rates nor samples drawn from a plant population. No inferential test is applied.

[Full grid](results/grid.csv) · [Factor summaries and grid digest](results/summary.json) · [Two-source simulation](results/line.csv)

## Differential execution

The [independent JavaScript oracle](../tools/differential.mjs) implements the intended equations for the five original tasks and Rank. The added task follows the originals so the five original streams stay identical. Seed `0x4517f00d` drives a fixed linear congruential generator. Each task receives 10,000 sequential rows including generation wrap, stale reads, invalid status, out-of-range values and deadline boundary cases. Compare the fault number and every output byte with the standalone Rust target, the same Rust kernel compiled to Wasm and a separate direct Wasm backend. Later scans can expose divergent persistent state. Internal state is not compared byte for byte. All three targets share a front end.

The same test compares the native and WebAssembly development tools' reports, proof files, listings, replay and generated code for each example. [Result counts](results/differential.json) record only completed runs. The script aborts on a mismatch. The test corpus is a regression test rather than a proof of semantic equivalence.

## Second engine check

The browser and Node both exercise V8. As a supplementary test after publication, [the Wasmtime harness](cross_engine.py) ran the actual controller binaries from the [0.1.0 offline ZIP](https://github.com/Ox24/clockwing/releases/download/v0.1.0/clockwing-0.1.0-offline.zip) under [Wasmtime 51](https://pypi.org/project/wasmtime/51.0.0/). The [archived record](results/wasmtime.json) lists the ZIP, ten module hashes, inputs and expected outputs. Each of the two Wasm backends handled the same 50,000 rows. All 100,000 controller calls agreed in status and output image. These are repeated observations of the same corpus.

Use the current repository and complete the ordinary build above. Add Wasmtime in an isolated Python environment. The first replay checks all six current tasks. The next two select just the original five. For the last command, put the historical ZIP in the current directory.

```sh
python -m pip install --only-binary=:all: wasmtime==51.0.0
python research/cross_engine.py --compare research/results/wasmtime-06.json
python research/cross_engine.py --original --compare research/results/wasmtime.json
python research/cross_engine.py --original --kit clockwing-0.1.0-offline.zip --compare research/results/wasmtime.json
```

The local comparison checks the corpus, expected outputs and exact direct Wasm bytes. Rust-derived binaries can differ across build systems and are compared behaviorally. With a ZIP, all module hashes and the complete corpus record must match. A record taken from a released ZIP also pins its outer digest. A pre-packaging record cannot include the hash of its own archive. The [test driver](driver.wat) is a separate Wasm module. Its loops and large data buffer belong to the batch harness. Its fuel limit catches accidental runaway work during the test. The result carries no timing claim. This supplement does not change the tagged programs, paper or released kits.

## Direct WebAssembly path bounds

[Binary inspection results](results/wasm.json) describe the five original direct modules and Rank. For each file, reconstruct its instruction tree using the [independent inspector](../site/inspector.js), compare its bytes and check the [Lean proof](../proofs/Wasm.lean). The diverter needs at most 116 counted operations for `begin` and 58 for `finish`. The [counting rule](../docs/wasm.md) ignores delimiters and host overhead. An additional [test](../tools/wasm_cases.mjs) covers 63 signed arithmetic cases, the 256-slot limit and negative controls that are valid Wasm outside the restricted subset. These tests are separate from the 60,000 rows.

## Per-module translation validation

The [post-release study](../validation/README.md) used the same five direct modules, verified against separate local CWV1 references. Each has an accepting initial scan and ten unsatisfiable counterexample queries. The [record](results/validation.json) includes the module and reference digests. The negative controls include 13 valid one-byte substitutions with unchanged structural reports and a wrong divisor that can trap. The one-microsecond deadline counterexample was replayed in Wasmtime.

## Multi-rate routes in version 0.2.0

[Which Sample Reaches the Fan?](../output/pdf/clockwing-routes.pdf) · [BibTeX](../paper/route-citation.bib) · [Counting argument in Lean](../proofs/Cooling.lean)

A second study uses the [three programs and their two links](../docs/routes.md) in `networks/cooling.route`. It holds the source phase at 40 µs and varies the other phases over all 750 × 1,000 integer pairs. The two treatments change only the fan's input history limit. The current-sample limit is 940 µs in both. The [event calendar](routes.py) constructs explicit earliest and latest deliveries, selects the last visible generation by binary search and follows both filter operands. The Rust implementation instead uses integer division and a backwards walk. The browser calculations are tested against every cell of both Rust sweeps and the two age distributions. A third check compares the browser formula with the cumulative distribution for all 2,001 integer limits from 0 to 2,000 µs. A 2,315-row replay comparison covers normal delivery, every single loss position in two traces and out-of-range values.

```sh
lean proofs/Cooling.lean
python research/routes.py --check
node tools/test_route.cjs
python validation/check.py --network --compare research/results/route-validation.json
```

Run these commands after the full build. The last uses the [validator dependencies](../validation/README.md). Omit `--check` from `research/routes.py` to regenerate the archive. The Lean file derives the exact number of admissible pairs for any integer history limit in the cooling example. It uses no CSV input. Run `python paper/route_figures.py` with ReportLab 4.4.9 to regenerate the three vector figures and compare the formula with the admitted set and both histograms. A changed history depth, a shortened history bound and a shortened current-age bound must each cause Lean to fail. The experiment also compares each controller image in the route proof with the words from its local proof.

| First outcome | History ≤ 1,940 µs | History ≤ 1,850 µs |
|---|---:|---:|
| Uncertain probe generation | 360,000 | 360,000 |
| Old current input at the filter | 171,000 | 171,000 |
| Uncertain filter generation | 113,880 | 113,880 |
| Old current input at the fan | 63,906 | 63,906 |
| Older filter operand exceeds the history limit | 0 | 36,048 |
| Admitted | 41,214 | 5,166 |

At the reference phases the current age is 922 µs. Summing the links' individual worst nominal offsets and charging endpoint uncertainty and work gives 1,172 µs. This simpler estimate would reject every configuration accepted in the first column. Both estimates refer to the current input. The older reading separately reaches 1,922 µs. The numbers are specific to this constructed case. The tighter treatment reuses the same pairs. Neither treatment samples operational frequencies.

[Outcome runs](results/route-sweep.csv) · [Frequencies and checksums](results/route.json) · [Replay](results/route-replay.csv) · [Direct module checks](results/route-validation.json)

## Desktop timing observations

The [probe](../examples/probe.rs) uses an ordinary Windows x86-64 process, a release build, monotonic timestamps, absolute 1 ms release targets and a sleep for the remaining time. It catches up without skipping overdue targets. A constant, fresh in-memory input isolates scheduling and scan overhead from transport. It takes three measurements per cycle, buffers all rows before printing, and makes no real-time scheduling requests. The columns measure from nominal release to wake, wake to the final gate timestamp, and gate timestamp to the return of a mock handoff. The intervals include instrumentation. The host workload and power settings were uncontrolled.

Run `python research/probe.py` for three new 5,000-cycle series in `tmp/probe`. The [archived traces](results/desktop) remain unchanged. The summary uses nearest-rank percentiles. Catch-up creates dependence between adjacent observations. No observed maximum is treated as an upper bound.

The example's 20 µs wake bound failed 14,934 times. Preparation exceeded its 44 µs allowance five times and the 10 µs tail was exceeded once. The gate rejected 9,373 candidates because it reserves the full tail. Measured completion passed the 180 µs deadline on 6,241 iterations, including some fallback computations. The longest observed wake delay was 15,599.4 µs. These are desktop observations, with no fieldbus or actuator. A scan that returns late may also deliver a fallback too late.

Run `clockwing audit examples/diverter.cw profiles/pac.host research/results/desktop/run3.csv` to see the contradicted assumptions and first violating cycles. The expected exit status is 1. A file with no violation leaves the assumptions unproven.

## A silent controller in version 0.3.0

How long can the most recent normal command remain visible if the task stops sending? Hold the timing profiles and controller images fixed. Give the sampler the largest permitted release age. Vary the last accepted offer through every offset `1..L`. Use one admissible nonfallback image per controller to distinguish the transitions. The image is synthetic and need not be reachable by the app. Keep the next snapshot valid and the independent health input high. Make no further submissions.

The [script](guards.py) reads each timing object, runs the Rust guard over both periods and checks publication, ticket, flags, visible values, last held edge and missing-result time. The CLI advances every tick. The experiment records events and requested observations. It uses no wall-clock readings. With `P` the period, `R` the handoff offset and `a` the last offer, all 362 runs gave `P+R−a` from that offer to fallback. The last visible command held for `P` ticks. Maximum age is the age of the **current snapshot** on the last discrete edge it contributed to. Retained state can carry older data.

| Task | Period | Offset count | Publication | Offer to fallback | Maximum age |
|---|---:|---:|---:|---:|---:|
| Envelope | 125 | 48 | 58 | 135–182 | 234 |
| Limit | 250 | 56 | 66 | 260–315 | 369 |
| Level | 500 | 44 | 54 | 510–553 | 599 |
| Sensor | 500 | 28 | 38 | 510–537 | 599 |
| Filter | 750 | 38 | 48 | 760–797 | 1,249 |
| Fan | 1,000 | 36 | 46 | 1,010–1,045 | 1,939 |
| Diverter | 1,000 | 64 | 74 | 1,010–1,073 | 1,419 |
| Thermal | 10,000 | 48 | 58 | 10,010–10,057 | 10,219 |

The time columns are in model microseconds. The three route controllers are exercised individually with a valid local snapshot. This experiment does not compose all guards with the earlier route proof. An earlier health trip or missed snapshot changes the first fault. The offer interval at a real interface may start later than tick 1.

Reproduce with `python research/guards.py --check` after the full build in the [circuit environment](../validation/README.md#checking-the-output-guard). Omit `--check` to write the two interval files. Compare the circuits separately. The CXXRTL run consists of two jobs using the kernel and 96 additional scenarios per task. The total is 154,272 simulated rising edges and 208 publications across eight controllers. The [technical note](../output/pdf/clockwing-guard.pdf) describes the model and limitations.

[All offsets](results/guard-intervals.csv) · [Extrema](results/guard-intervals.json) · [Symbolic comparisons](results/guards.json) · [Circuit simulations](results/guard-sim.json) · [Guard interface](../docs/guard.md)

## Sampled timing in version 0.4.0

[Technical note](../output/pdf/clockwing-timer.pdf) · [Interactive offset grid](https://ox24.github.io/clockwing/timer.html) · [Compiler contract and derivation](../docs/clock.md)

**Question.** How much can the time of the first qualifying handoff vary if a Boolean level is sampled every 1,000 µs, a 2,000 µs delay is required and each sample may be 0 through 10 µs late? Assume a sustained sampled high and 106 µs of work. All times are integers relative to the receiver's clock.

**Design.** The [timestamp oracle](timers.py) forms the absolute time of each observation and subtracts the first. Its decision is independent of the clipped count in the controller. It enumerates all 14,641 four-offset tuples once. The fifth sample goes low. An additional 4,202 scans cover discontinuities, prolonged highs, invalid metadata, 32-bit job boundaries and adjacent passing and failing values of the work and age guards. The CLI comparison includes all four exposed state cells. The standalone Rust and two WebAssembly comparisons include the status and all 128 output bytes. A separate [V8 test](../tools/test_timer.cjs) checks the first qualifying reading, edge flags and complete response histogram for the four-offset grid.

**Results.** Of 77,407 scans, 77,384 were accepted and 23 rejected. All engines agreed on the checked fields for their respective corpora. The third reading qualified in 7,986 schedules and the fourth in 6,655. Eleven combinations reached 3,115 µs. See [the record](results/timers.json) for the input, output and direct binary hashes. The 1 ms jump at one tick of jitter is a property of the specified integer model. Neither the distribution of offsets nor the assumed work bound comes from a field measurement.

After the ordinary build, in the Wasmtime 51 and Z3 environment, run

```sh
python research/timers.py --check
node tools/test_timer.cjs
python validation/check.py --timed --compare research/results/timed-validation.json
python research/cross_engine.py --original --compare research/results/wasmtime-04.json
```

The last command checks the five historical tasks using the rebuilt kernel. The [0.4.0 record](results/wasmtime-04.json) is separate from the [0.1.0 ZIP record](results/wasmtime.json). Building Rust-derived Wasm on another platform can change its hash. The direct-module and input/output hashes must still reproduce. The [two new circuit checks](results/timed-guards.json) and [43,946-edge comparison](results/timed-guard-sim.json) extend the output-guard experiments with both timed tasks in their own records. Use the independent [logic environment](../validation/README.md#checking-clocked-tasks).

The two-node [route](../timed/warm.route) uses a 2 kHz producer and 1 kHz receiver. Its reference replay drops one chosen generation, verifies the preceding generation cannot substitute for it and tests resumption. The 256 and 3,256 µs bounds cover current and potentially influential observations during successful operation.

The release preserves the existing studies. This supplementary experiment uses the same AI assistance and independent preprint status described above. No industrial hardware was involved.

## Executable paths in version 0.5.0

[Which Scan Costs More?](../output/pdf/clockwing-refinement.pdf) starts with two questions. Does the exact WebAssembly file agree with a reviewed register program? Which paths can the host actually take, including the publication of a fallback?

Rebuild with the reference versions and use the Python environment for [translation validation](../validation/README.md#reproduce-the-checks). Keep this separate from the Yosys environment.

```sh
lake build
python tools/build.py --verify
python tools/check_delivery.py --full
python research/paths.py --check
python paper/refinement_figures.py
```

- [Proof generation](../tools/delivery.py) compares literal bytes to the ten actual modules and checks the common library and individual instances with Lean. [Negative controls](../tools/check_delivery.py) change the deadline immediate and the final data byte separately, falsify a count and a price, and supply extra proof text for comparison. Controls also exercise an unaligned task whose input must equal 491 and a full 256-slot program. `lake build` checks the individual modules with the same version of Lean.
- [The symbolic experiment](paths.py) asks whether any of four failures can occur per binary. They are a trap or protocol violation, an excessive joint count, an excessive matching finish count, and an excessive preparation count with in-range state. The first three use arbitrary old state. All 40 queries are unsatisfiable. Remove the invariant from the fourth query and one controller admits a longer run. Level sees old state 2,000 and input 0, computes 1,500, records a postcondition violation and spends 120 instructions on preparation. The 116 bound is valid for histories starting at initialization.
- [V8](counts.cjs) and Wasmtime each run a stock module and a metered copy with a counter before every counted opcode. Each case starts with a new instance and two zero-input scans, writing and reading 128 bytes each time. The second job exercises acceptance, stale input, invalid source, sequence mismatch, a late gate or clock reversal. Across 480 executions, corresponding status values and all 128 output bytes agree, as do the instrumented counts. The two engines share the meter transformation. The Lean proof reads the original bytes, so it has no dependence on that transformation.
- [The archive](results/paths.json) contains the file digests, exact counts, witness outcomes and transfer sizes. Seven controllers have a strictly higher stale charge than a successful publication. Diverter ties. The two clocked tasks have more destinations and cost more on success. Adding independent structural maxima overstates the actual joint peak by five to seven operations. These are unit-weight counts. A uniform nanosecond price, clock readings and fixed stage budgets require external evidence.

The direct controllers are byte-identical to the files in the earlier data validation records. The new claim is the connection from a particular file to the scan, history and timing obligations in a restricted semantics. The [proof guide](../docs/refinement.md) names the statements and limitations. Running `python research/paths.py` without `--check` replaces the archived JSON. Use `--kit --check` to read the prepared files in an extracted kit.

## Device latches and lost writes in version 0.6.0

The [device note](../output/pdf/clockwing-latches.pdf) asks which command reaches an output register, how many loss patterns give the same log and how to assign a fixed number of diagnostic labels. It assumes one ordered arrival per slot at most, a known first delivery, a register that retains values on loss and complete observations. Input words and traffic are constructed. No inference about the frequency of faults on a network follows.

After the ordinary build, use the [host and ARM instructions](../docs/domain.md#c-and-ethercat-experiments). The build uses C11 for the desktop probe and the pinned Rust compiler for generating firmware. Use the same environment as the [validation checks](../validation/README.md#reproduce-the-checks) for the path study.

```sh
lake build
python tools/devices.py --verify --arm
python tools/tracking.py
python tools/check_tracking.py
python research/arm.py --check
python research/latches.py --check
node tools/test_latches.cjs
python research/paths.py --devices --check
python research/cross_engine.py --compare research/results/wasmtime-06.json
python paper/latch_figures.py
```

- [The event calendar](latches.py) evaluates every integer target 0–999 for 99 upper delay bounds and 21 error radii. It uses four independent inequalities at the adverse timestamps. The [browser experiment](../tools/test_latches.cjs) computes the same accepted sets from the compiled admission intervals. Of 2,079,000 points, 26,236 pass. Moving the latch admits 1,008 parameter pairs versus 363 for the fixed offset of 360.
- A replay script compares all 4,096 delivery masks for an initial closed state and twelve detector readings. It verifies register selection, local status, age, deadlines, parity and command bits. It reconstructs the loss pattern for each Rank trial. The browser independently explores all 16,777,216 detector and loss pairs under nine encodings. It enumerates distinct histories as consecutive four-bit symbols. Python uses the recurrence for the number ending in each symbol. A digest covers all nine counts for every word in fixed order. The [record](results/latches.json) keeps totals, histograms and command multiplicities.
- A smaller independent check enumerates every labeling on 241 command words (30,721 assignments and 2,450,960 complete paths). The [Lean proof](../proofs/Labels.lean) covers arbitrary fixed words and positive label counts. The [observation proof](../proofs/Observation.lean) establishes both directions of the timing correspondence. It also checks a three-write example where maximizing the number of histories leaves more decisions unresolved under a specified distribution.
- A mixed byte and word [test](../hosts/words.c) covers all 65,536 signed words. In the [timer experiment](../hosts/ticks.c), read offsets run from 1 through 1,000 ns. All 499,500 early decisions and 999 excess response bounds are rejected in 4,005,000 scans. Optional compilation against the pinned IgH header repeats the ten status cases without a master library.
- [Cortex-M4 traces](results/arm.json) contain load hashes, instruction counts and stack observations on six finite controller logs. The largest observed displacement drops inside the scan from the batch maximum of 3,100 bytes to 2,372. Both numbers include the controller. No task, interrupt or peripheral outside the harness is represented.
- [Rank path data](results/rank-paths.json) and [symbolic transaction checks](results/rank-validation.json) refer to the same bytes. Their scope is separate from the C and ARM experiments. [The new Wasmtime record](results/wasmtime-06.json) covers both Wasm targets for six tasks, giving 120,000 scans on 60,000 input rows. The [historical ZIP check](#second-engine-check) remains available.

Run `research/latches.py` without `--check` only to replace its data record. Use `--kit` on `research/latches.py`, `tools/devices.py`, `tools/tracking.py`, `research/paths.py` and `research/arm.py` to verify the generated artifacts in an extracted CLI release. The other scripts require the source build.
