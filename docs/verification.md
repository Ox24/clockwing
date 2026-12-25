# What each check establishes

| Tool | Question | Success | Main limit |
|---|---|---|---|
| `eval FILE CALL…`, `test FILE CASES` | Do individual calls and sequences behave as expected? | Values, state within a sequence and expected precondition refusals | Only the supplied cases, no clock |
| `simulate FILE HOST RUN` | What happens when delivery metadata changes? | Typed results, detected faults and reset across the replay | The caller supplies stamps, including any violations of the model |
| `check FILE` | Is every function well formed? | Types, ranges, bounded expansion and local storage | No proof of assertions or elapsed time |
| `check FILE HOST` | Can the selected entry meet these costs? | Arithmetic admission, workspace, response and relevant freshness or phase constraints | Assumed prices, no shared workload |
| `explore FILE [FUNCTION]` | Is there a bad argument or previous state in the declared ranges? | Complete finite check when the product has at most 500,000 cases | Previous state may be unreachable |
| [`refute FILE CASE`](#check-a-counterexample) | Can a valid sequence of calls from initialization violate a function obligation? | Lean checks the supplied call history, first failed instruction and negation of the library claim | One function and a concrete sequence. No time claim. |
| [`verify FILE`](functions.md) | Does every definition meet its functional obligations? | Lean checks the original source, including unused helpers, and initialization witnesses | A library has no deployment or time claim |
| [`verify FILE HOST --emit DIR`](origin.md) | Does the delivered guest meet the specified entry and host model? | Admission, solver checks and a source-to-binary proof for the selected entry | Requires Z3 and Lean, time and execution model are conditional |
| `prove` | Can a valid input sequence violate an assertion or postcondition? | Exhaustion of the finite reachable graph | Budget exhaustion is inconclusive |
| [`contract --verify`](contracts.md) | Can the same inputs and old state permit another result? | Lean proves agreement or validates a pair of legal results | Use `--state` to include memory, `--packed` to compare inactive payloads and `--require-unique` to reject alternatives in a build |
| [`review_contract.py`](contracts.md#review-a-claim-without-the-compiler) | Can I check agreement or a particular alternative directly? | Fixed Lean script checks the source, conformance, admissible initialization and requested claim | One successful reaction over declared ranges |
| `smt` + Z3 | Is there an in-range state and input that violates the functional contract? | `sat` then `unsat` | Over-approximates reachable states |
| `vc` + Lean | Can Lean prove the emitted functional proposition? | Kernel accepts the proof | Conditional on preconditions and translation |
| `lean` + Lean | Do these numeric assumptions imply the timing bounds? | Checked instance and general lemmas | No machine timing measurement |
| `wasm` + [module inspector](wasm.md) | Are the direct module bytes in the restricted subset? | Lean checks the serialization and path bound | Erases values and engine cost |
| [`refine`](refinement.md) | Does this exact direct file implement the checked register program? | Byte identity in both directions, state invariants, call histories, output semantics and measured paths in a closed model | Source translation, model fidelity, engine and deployment remain external |
| [`expand`](origin.md) | Does Lean recover the task from the source and profile? | Independent reader, layout, private state, profile arithmetic | No functional or binary proof at this step |
| [`attest`](origin.md) | Does the actual module implement these source bytes? | `Origin.from_source` binds source, host and guest, including error paths and byte transfers | Formal source semantics, engine behavior and real costs need separate review |
| [`review_library.py`](#review-every-function-from-source) | Can I check all functions directly from their definitions? | A fixed Lean proof reads the library or project, checks every declared size and confirms a valid initial call per definition. |
| [`review.py`](origin.md) | Can I check these three files without compiler output or Z3? | Fixed Lean script proves the file theorem and exhibits a successful initial call | Requires a trusted checker and a feasible initial example |
| [`events --verify`](events.md) | Are queue capacity, start and handoff bounded for all legal arrivals? | Separate guests, private state and FIFO prefix induction under minimum gaps | Requires bounded dispatch, service, correct FIFO behavior and one processor |
| [`mixed --verify`](mixed.md) | Can periodic jobs and sporadic events use the same FIFO queue? | Check a distinct response bound per entry, including interference from earlier releases and ties | Fixed phases for periodic entries. Minimum gaps for events. A refusal alone leaves the timing question open. |
| [`mixed --witness FILE --verify`](mixed.md#verify-the-counterexample) | Can an allowed dispatch order force a deadline miss? | Check the complete release prefix, exact guests and a strict lower bound on handoff | Here success confirms a violation. This test can miss failures that depend on positive service time. |
| [`system --verify`](systems.md) | Does every release reach handoff by its absolute deadline? | Charge every path, prove service, honor each deadline and separate all reservations | Single processor, bounded wake, correct dispatch and declared upper costs |
| [`review_system.py`](systems.md) | Can I reconstruct the system theorem from data alone? | Checks the manifest, program and profile files, numbered guests and feasible starts. Use `--events` for sporadic FIFO or `--mixed` for both release classes. Add `--witness FILE` for a negative claim. | Trusted manifest paths and project library |
| [`price --verify`](refinement.md#price-a-transfer) | What opcode price would fit a specified transfer? | Checks the artifact, both budgets and their integer threshold | Target pricing, host costs and truthful clock readings are assumptions |
| [Translation validation](../validation/README.md) | Does one direct module implement its CWV1 transaction? | Symbolic agreement for values, traps, state and fault outputs | Python models and solver trusted, separate from Lean |
| [`route`](routes.md) | Does a multi-rate line preserve sample identity and age? | All job residues fit every prefix, including any requested finite input history | One input and output per node, uninterrupted successful scans for history |
| `schedule` | Can any two independent reservation windows intersect? | All pairs separated for all releases | Single common clock, one lane, fixed phases |
| `place` | Where can the first task run around fixed peers? | Earliest possible phase and update ceiling | No rearrangement of existing tasks |
| `run` | What happens on a given trace? | One result per well-formed row | Samples only |
| [`domain`](domain.md) | Does the handoff reach a particular sampling event? | Disjoint bit layout, exact target interval, trace replay and loss bounds | Single register with specified setup, hold, timing, metadata and source bounds |
| [`tracking.py`](domain.md#from-a-guest-file-to-five-physical-bits) | Does Rank use the intended pins and are the possible histories complete? | Checked direct guest, pin mapping and maximal catalog under fixed seven-label encodings | Valid uninterrupted calls and independently observed register with a known initial write |
| `bus` | Do the process images refer to the intended samples? | Session, sequence, timestamp, health and mapping checks on a capture | Supplied driver data and timing |
| [`guard`](guard.md) | When can a separate publisher expose a result or fallback? | Lean checks the classified event contract and timing. Separate circuit checks cover register transitions | Independent clock, coherent snapshots, correct metadata and safe restart required |
| `audit` | Do observations contradict the stage budgets? | No counterexample in the file | Cannot infer upper bounds |

`build` requires admission. It does not silently invoke Lean or Z3. All runtime guards stay in the target. For a release, run the proof checks separately against the exact task, profile and compiler revision. An edited theorem proves only the edited statement.

If the submitted WebAssembly differs from the encoding for the source and profile, the independent reader reports the first differing byte, counting from zero. For a strict prefix it reports the length of the shorter file. This early comparison can only reject a file. On a match, Lean must still prove both encoding and decoding in the kernel.

## File and proof scope

- A [structured file](functions.md) contains ordinary functions and an optional entry. [The library theorem](../proofs/Library.lean) quantifies over each definition recovered by the source reader. Entry verification instead follows the selected function and everything it calls. Run both before publishing a reusable library and its deployment. A [supplemental theorem](specifications.md) can tie the same source to an independent mathematical specification, including a property over a finite sequence of calls.
- With functions, `verify FILE HOST` checks the same entry as the `--emit` form without saving its files. In the [original notation](language.md), `verify TASK HOST` runs admission, the two solver queries and the functional and timing Lean proposals. Add `--emit DIR` to include the direct guest or use `attest` for a supplied file.
- A [project](functions.md#multiple-files) adds ordered source boundaries. The checker reads the project manifest and each source. A standalone linked file only supports a claim about its own bytes.
- The [independent reader](../proofs/Functions.lean) gives meaning to structured source by expansion. It uses its own token trees, resolution, guarded flow and range rules. The reader and its definitions are part of what one must review. [Iteration proofs](../proofs/Iterations.lean) cover the reader's actual range plan. For in-range endpoints they establish the number of reserved positions, the exact ordered list of selected indices, and agreement for any accumulator step that skips inactive positions. The reduction theorem needs only a right identity. These results leave the translation of general statement bodies open. [Source traces](functions.md#step-through-a-call) separately compare the direct interpreter and the register program on specific calls.
- Every release of an admitted deployment is covered in the specified model. An entry with only a deadline describes one isolated invocation. For recurring work, choose a release model and justify its service and arrival assumptions.

## Review every function from source

Use a trusted checkout or native kit with Python 3.11 or later and Lean 4.19.0 including Lake. The reviewer takes a `.cw` module or a `.cwp` project. You can also use it when the library has no entry.

```sh
python tools/review_library.py programs/library.cw
python tools/review_library.py programs/center.cw --json
python tools/review_library.py projects/mailbox/library.cwp
python tools/review_library.py programs/packets.cw --initial 'route=0,1,1,0,2,7,9'
python tools/review_library.py projects/delay/delay.cw --json
```

The last example has a precondition on the message length. The default witness picks the value nearest zero in each input field. The default length of zero violates `msg.bytes > 0`. The supplied witness gives tag 0, length 1, urgent 1 and four queue capacities. Arguments are integers in field order. Include all elements of an array, record fields in declaration order, and all stored fields of an optional or enum value. Supply Booleans as 0 or 1. Do not include an execution time or old state. Repeat `--initial` for different definitions or sizes, such as `--initial 'mean[1]=-9' --initial 'center[2]=-1,1'`. A witness establishes that a legal first call **exists**. The functional proof still covers all admitted calls and all declared previous states.

For named modules use canonical names such as `--initial 'Peak.measure[2]=1,-2'`. The reviewer checks private functions as well. A public alias is a call-site convenience. A declaration belongs to one module and has one identity, even when imported several times. The [interface proof](../proofs/Interfaces.lean) traces every public member of a parsed document to a marked definition in the source. The [feature exercise](../projects/features/) checks this with repeated private names, a deliberate dependency change and a source edit that preserves guest bytes.

[The driver](../tools/review_library.py) freezes the supplied bytes, hashes them and passes only data to a [fixed proof](../tools/ReviewLibrary.lean). It does not invoke Clockwing, Cargo, Z3 or a WebAssembly runtime. It does execute the trusted Lean and Lake code from the reviewer's kit. Keep that kit and its build cache separate from the submitted files. Never run a submitted proof, build configuration or compiled Lean module as part of this review.

1. Lean reads the bytes again, expands the functions in declaration order and checks that every proposed instruction list is the one obtained from source. For a project it also proves that the original manifest and files assemble to those bytes.
2. It checks private state ownership, valid storage layouts and a first call from the declared initial state for **each** definition.
3. It proves the obligations for arbitrary arguments and old state subject to their domain. The [composition lemma](../proofs/LibraryReview.lean) pairs those proofs with the exact ordered expansions to obtain `Functions.Checked`. The [family theorem](../proofs/Families.lean) then applies to every size in each declared interval.

The report lists each name, operation count and number of private state cells. `--json` includes a digest of the linked source and each original project file. A missing obligation, invalid witness, tactic failure or timeout leaves the claim unestablished. A library result alone says nothing about a particular guest, a deadline or uniqueness. Check these separately with [independent delivery review](origin.md) and [contract review](contracts.md#review-a-claim-without-the-compiler).

The independent reviewers use Lake to build local proof modules and locate the project's Lean toolchain. Each review then runs Lean directly with those modules and the standard library. The time limit applies to that proof process. A timeout is inconclusive, and never establishes a counterexample or a successful proof. Checking time on the development machine is separate from application timing.

## Verify multiple source projects together

`clockwing verify A --with B` proves every definition of both sources in one session. Append `--plan` for a proposal without a proof, or `--fresh` to repeat the verification without transferring results. [Proof reuse](reuse.md) describes the source comparison and the independent `tools/review_group.py` checker. All entries get fresh proofs. Verify each target and guest separately.

## Check a register assignment

Use `clockwing ir projects/pulse/pulse.cw --slots` to list each request, its register and the earliest request that computed it. `clockwing verify projects/pulse/pulse.cw` checks all the numbers through `LibraryProof.slots` and the meaning of the assignment through `LibraryProof.sharing`. For an independent check run `python tools/review_library.py projects/pulse/pulse.cw --json`. The `slots` list for `detect` has 82 elements and 58 distinct values. The [equivalence proof](sharing.md#what-lean-establishes) covers initial values, admitted inputs, ordered writes, successful histories and the first violated promise. The deployment proof checks the assigned program against the actual guest and recalculates its timing bound.

## Check a state invariant

[State invariants](invariants.md) express relations between persisted values. They are checked on the actual initial values. Verification also requires a feasible call from initialization, a proof of preservation on every admissible transition and agreement between the two occurrences of each predicate.

- `clockwing verify FILE` and `python tools/review_library.py FILE` check all expanded definitions. They establish the property for histories of admitted calls and resets.
- `clockwing verify FILE HOST` and `python tools/review.py FILE HOST GUEST` cover the selected deployment. At the end of every finite list of calls to the decoded guest, its published memory satisfies the predicates. An open transaction can hold intermediate values that would fail the predicate if published.
- A state predicate says nothing about whether an output is the right answer. Use result clauses and, when needed, a separate functional specification such as the [four-sample proof](../projects/rolling/Behavior.lean.inc).

The independent binary reviewer allows up to 30 minutes for the offline Lean proof. The tool has separate, shorter limits for preparing dependencies and locating Lean. A timeout is inconclusive. Retry on a less busy machine. Neither the duration of a proof check nor its timeout affects the program’s deadline or the assumptions used for admission.

## Verify a typed fold

The [order theorem](../proofs/Iterations.lean) relates masked positions to an ordinary left fold, including the first error. The [application proofs](../projects/fold/Meaning.lean.inc) use the actual sources for four decimal digits and 128 ordered updates. In the native kit, check both, verify the entry binaries independently and replay the [first-minimum counterexample](folds.md#keep-the-first-minimum).

```sh
python tools/test_folds.py --kit --full
node research/folds.mjs --kit --check
```

## Check a restart and the first result after loss

The [restart rule](recovery.md) applies before evaluating the child’s preconditions. The proof checks the stored invariant, the selected initial or retained values and all proposed updates. `verify FILE` proves the stated local obligations. To check a property over a sequence of calls, the [recovery test driver](../tools/test_recovery.py) appends application theorems to regenerated source proofs and checks their dependencies.

```sh
clockwing verify projects/recovery/transmit.cw --with projects/recovery/receive.cw
clockwing verify projects/recovery/receive.cw projects/recovery/receiver.host --emit checked-receiver
python tools/review.py projects/recovery/receive.cw projects/recovery/receiver.host checked-receiver/program.wasm
python tools/test_recovery.py --kit --full
```

The last command checks the [packet-selection and timing argument](../projects/recovery/Link.lean.inc) as well as independent reviews of the deployed examples. Omit `--kit` in a source checkout. The proof assumes an intact pair of packets after a disturbance, a mailbox that selects the greatest arrived source generation and the declared service and clock bounds. Its 2,320 µs result runs from an actual disturbed receiver release. The [example](../projects/recovery) distinguishes this claim from a deadline on a single call.

## Check a history contract

The [independent reader](../proofs/FunctionSyntax.lean) reads `history N` from the source, including size specialization. [The proof](../proofs/Retention.lean) considers two arbitrary earlier states and a common sequence of N + 1 argument tuples. When both executions finish all calls successfully, the final returned fields agree. An unannotated function imposes no such obligation. `ReviewLibrary.retained` and `LibraryProof.retained` check this for every annotated definition. The reviewer's JSON includes `history` only when a definition declares a bound.

Use `clockwing verify FILE` to check every definition. The selected-entry verification with a host does not establish that unrelated or separately annotated helpers meet their own standalone bounds. See the [proof rules](history.md) and [independent checks](../tools/test_retention.py).

The [route certificate](routes.md) separately bounds communication in time. `clockwing route FILE --check Route.lean` compares the proposal with regenerated text and checks the regenerated proof. A successful comparison establishes agreement with the generated parameters and operations. It does not authenticate the input files, prove the truth of assumed costs or validate a diagnostic trace.

## Check a counterexample

Run proof commands from the kit or checkout root so Elan sees the pinned `lean-toolchain` file. To work elsewhere with no default toolchain, first set `ELAN_TOOLCHAIN=leanprover/lean4:v4.19.0` in that shell and check `lean --version` from the working directory. Install the pinned toolchain with `elan toolchain install leanprover/lean4:v4.19.0` if needed.

A counterexample to a contract can start in a state that the program never enters. A regression test must start with the actual initial values. The [worked example](../projects/window) illustrates the difference.

### Find and save

Use `explore FILE [FUNCTION] --save-case NEW.cwt` or `verify FILE [HOST] --save-case NEW.cwt` for structured sources and projects. Without a host, `verify` checks all definitions. With a host it checks the entry and its expansion. A violation remains a nonzero exit even when the file is written. The solver path first obtains a satisfying answer and a complete assignment to the requested numeric observations. The evaluator derives the failed instruction again. Missing, duplicated, inconsistent or out-of-range observations cannot produce a regression.

1. Recover the argument and prior scalar cells. A slot identifies one zero-based instruction in the expansion, so different calls or iterations on the same line can be distinguished.
2. Start at the declared seed. Search breadth first through successful function calls, retaining one predecessor per distinct state. Enumerate typed values, including one canonical absence for an option. On a large input domain, the search can first try the target tuple as a **typed input** to a delay register. It must still reach the target by executing the function. No command sets the cells directly.
3. Require the exact previous cells, including inactive fields. A fault that resets to the seed cannot shorten a successful prefix. On exhaustion of this finite graph the chosen cells cannot be reached this way. At 32,768 attempted transitions the search can instead stop with **unknown** reachability. This cap is separate from the 500,000 contexts in `explore`.
4. Format the proposed test and read it back. The source interpreter and register machine must agree on each call, result, fault and stored state. The final call must reach the same prior cells and violate the same first obligation. Write only to a new file.

No file is expected on successful verification, timeout, invalid model, rejected timing assumption or failed replay. A different witness could still have a successful prefix. The search neither exhausts all possible failing witnesses nor proves correctness by failing to find one. The [source implementation](../src/compiler/functions/execute/regression.rs) is a test generator outside the proof.

### When no initialized test exists

[Dual rails](../projects/window/rails.cw) store a bit and its complement. Equal cells lie in the declared ranges and violate the output clause. [Rails.declared_fails](../projects/window/Rails.lean) refutes the universal library claim. The same proof file establishes that every initialized run preserves the sum of the bits at one and that **no** test can reproduce any violation. This stronger conclusion uses an explicit invariant proof. The [annotated version](../projects/rolling/rails.cw) declares the relation directly and passes verification. A failed search on its own does not provide such a theorem.

### Check the negative claim

```sh
clockwing refute projects/window/broken.cw projects/window/sequence.cwt
python tools/review_case.py projects/window/broken.cw projects/window/sequence.cwt --expect push 10 --json
```

Success means **the violation is proved**. Both commands check one test group of `accept` calls to one concrete function. A successful group prefix is mandatory. The final call must satisfy its preconditions and fail a checked obligation. A refused input, an incorrect expected answer, a malformed test and a fully successful execution are rejected. The test comment is descriptive. Changing its claimed line or slot cannot change the derived instruction. The optional `--expect` checks a particular name and slot.

In [Counterexample.lean](../proofs/Counterexample.lean), `ClockwingCase.inspect` independently reads both byte strings. The theorem `sound` establishes `Reproduces`. It identifies a function in the expanded source, its initialized state, a `Completed` prefix and a `Breaks` derivation, in which every earlier obligation in the last call holds. Then `refutes` derives `¬ Functions.Checked source`. One broken definition suffices to refute that universal claim. This result says nothing about unrelated functions, host timing or what the correct answer should be.

Use `refute FILE TEST --lean` to print a **proposed** script. `--check Case.lean` first compares it with a fresh generation and checks only the regenerated text. For independent review use the [fixed checker](../tools/review_case.py) in a trusted checkout. It needs Python and Lean with Lake and uses no compiler, generated producer proof or solver. It reads a `.cwp` manifest and each dependency when given a project and reports input digests with `--json`. A timeout or inconclusive check leaves the claim unestablished. Check a repair with both `test` and `verify`.

## Functional contracts

The compiler resolves identifiers to earlier slots, checks the interval of each expression and rejects any possible signed overflow, zero divisor, overlapping port or incomplete assignment. The declared state ranges are inductive candidates. They contain the initial state and each next value must fit its declared interval. This analysis can be conservative. `x - x` can receive a wide range even though its mathematical value is zero.

The `prove` explorer starts at initialization, enumerates every tuple in the input box and inserts previously unseen states into a breadth-first queue. A precondition refusal resets the state, which is already included. Every reachable state must have at least one permitted input. A failing trace is shortest in scan count for these transition semantics. This exploration isolates the program from transport and elapsed-time faults by using a valid zero-time stamp. The default CLI limit is 100,000 transitions. The browser uses 50,000.

The SMT and functional Lean generators separately translate the instruction list into mathematical integer constraints. Comparisons produce 0 or 1. Boolean conjunction and disjunction are minimum and maximum on that domain. Division uses sign and magnitude to model truncation toward zero. Obligations include assertions, postconditions, destination ranges and intermediate bounds. Z3 first checks for a permitted input at the actual initial state. It then removes the initial-state restriction and seeks a counterexample. An `unsat` first response means the task can never leave initialization via an accepted scan. For later dead ends use `prove`. A second `sat` may describe an unreachable old state. On a second `sat` the CLI requests a model with named inputs, old state, staged values and failing line numbers. `unknown`, solver errors and timeouts provide no proof.

The [Lean IR model](../proofs/IR.lean) interprets the concrete list over decoded integer inputs and state. `Scan.shape` checks earlier register references, slot count and complete port extents. `Scan.layout` compares accesses with the declaration tables and checks for overlap and invalid initialization. `Scan.bridge` checks definitional equality between that interpretation and the separately generated formula. `Scan.correct` proves the resulting conditional obligations. The separate `Instance.image_matches` theorem checks the [encoded controller words](object.md). Byte execution in Rust, the physical wiring and transport remain outside these proofs.

Also run a domain check to exclude vacuity. The generated proof tactic handles the examples, but arbitrary nonlinear arithmetic or complicated conditions can defeat automation. A failed tactic does not establish a bug. Inspect the emitted statement before supplying another proof. `#print axioms` makes dependencies visible. The checked examples use Lean's standard foundations and no proof holes. Run `python tools/adversarial.py` after the release build to try false postconditions, changed instructions and invalid numeric certificates.

### How the independent checker handles comparisons

Some algorithms depend on the input only through a few yes or no decisions. In the [edit-distance example](../programs/edit.cw) the nine symbol comparisons control the recurrence. After checking range information, Lean can replace up to nine distinct comparisons by independent Booleans and check the stronger statement by kernel reduction. Repeated occurrences of the same expression share one Boolean. Every real input induces such an assignment.

The reverse implication fails. For instance, `x < 128` and `128 <= x` cannot both hold. If the abstraction loses information needed by the proof, the checker returns to the original goal. It can try integer arithmetic on correlated thresholds of one input or the general predicate tactics. None of these strategies adds a solver result as an axiom. Exhausting them leaves the claim open.

The [tests](../tools/TestComparisons.lean) exercise repeated decisions, dependent tests, multiple inputs and the size limit. Run `lake build` followed by `lake env lean tools/TestComparisons.lean`. The [external minimum-distance proof](specifications.md#two-ways-to-pass-a-weak-check) supplies an independent requirement that the local clauses omit.

## Contract determinacy

Run `clockwing contract TASK --verify` after conformance to search for other permitted results. The Z3 query compares the implementation with another assignment to every writer. Lean checks the original source bytes. A positive proof covers all pairs. A negative proof contains a particular program result and a permitted alternative. Neither result decides whether the specification expresses the intended behavior. The [detailed reference](contracts.md) describes the two scopes, non-vacuity, solver checks, proof replay and the separate strict mode for automation.

## Timing assumptions

A host supplies a 16 KiB maximum profile. Each scalar is required once. Durations are integer microseconds. The fields `fixed`, `step` and `commit` must be positive.

| Field | Obligation |
|---|---|
| `jitter J` | Delay from release to the start of work, including wake-up and snapshot acquisition |
| `fixed B` | Fixed work after snapshot, including adapter, validation, staging, any uncovered interference and time reads |
| `step K` | Upper bound per visited instruction, including the slowest opcode on this target |
| `commit H` | From the elapsed-time read through final checks and complete handoff, including the fault path |
| `memory M` | Space available for one kernel Machine in bytes |
| `phase x` | Nominal release offset between 0 and period minus one |
| `skew r` | Symmetric bound on each producer's epoch error relative to the consumer |
| `link name s a b` | Signed nominal sample epoch, then earliest and latest delivery from that sample |

For N instructions the work bound is `C = B + NK + H`. Require `J + C ≤ D` for every invocation, including the handoff of a fault response. Periodic and sporadic entries also require `D ≤ T` for their period or minimum separation. A single call makes no claim about the next arrival.

The fixed workspace is 256 four-byte registers, two banks of 16 four-byte cells and a 128-byte output image. This totals 1,280 bytes. It excludes the input image, immutable task and code, host buffers, stack, registers saved by the CPU, and engine overhead.

### Deadline and data age

A deadline bounds the time from release to handoff. The `fresh` limit F bounds the age of the current data at handoff. Even with no network or clock skew, the time the data becomes available matters.

| Local entry | When the data is sampled | Required age bound |
|---|---|---|
| `every T` | At wake-up | `C ≤ F` |
| `sporadic T` | At event arrival | `J + C ≤ F` |
| Single call | At invocation | `J + C ≤ F` |

For example, `maximum` has `J = 10 µs` and `C = 84 µs` on the [example profile](../profiles/local.host). Set the deadline to 94 µs and the age limit to 84 µs. A periodic job with a local snapshot passes both tests. A call or event can meet the same deadline yet deliver 94 µs old arguments, so admission fails. Setting the age limit to 94 µs admits all three. This assumes a valid entry, enough workspace and no other restrictions.

[LocalBounds.lean](../proofs/LocalBounds.lean) proves both directions for the actual host admission predicate. Assume a local profile, no timer obligations and valid phase and wake settings. Admission is equivalent to having enough workspace and meeting both bounds for every allowed delay, initial age and amount of work. To show necessity, take the largest allowed values together. To show sufficiency, any smaller values respect both upper bounds. A rejection identifies a failed requirement at that endpoint. The endpoint need not be physically reachable. Arguments that predate invocation need an additional age bound.

The [boundary study](../research/results/local.json) varies all three limits by one unit on either side of equality. For messages from other nodes the age calculation uses the source epoch and arrival interval instead.

### One shared period, one intended generation per input

All producers and the consumer use period T. For generation k subtract kT from all event times. Link i samples at `sᵢ + δᵢ`, with `|δᵢ| ≤ r`. Delivery takes between aᵢ and bᵢ. The next generation may arrive as early as `sᵢ − r + T + aᵢ`. A read simultaneous with a publication sees the new image. A snapshot happens at `x + u` with `0 ≤ u ≤ J`. Handoff follows within C. Let

```text
L = maxᵢ(sᵢ + bᵢ)
V = minᵢ(sᵢ + T + aᵢ − J − 1)
A = minᵢ(sᵢ + F − J)
U = min(V, A − C)
```

Every intended message must be present. The next one must not have replaced it. Even the oldest current input must be timely at handoff. These conditions are jointly equivalent to

```text
max(0,L+r) ≤ x ≤ min(T−1,U−r).
```

The one-tick subtraction handles the strict overwrite boundary. Necessity follows by choosing a latest arrival with an earliest read, then an earliest next arrival and oldest stamp with a latest read and longest work. Sufficiency follows by monotonicity. The exactness claim is relative to the stated box of possible event times. Correlations can make that box pessimistic.

The maximum signed clock margin is reached by clamping the floor midpoint of L and U to the period. A negative margin indicates a conflict even at zero skew. For a free phase choose the earliest possible phase `q = max(0,L+r)`. If q exceeds T−1 or q+r exceeds V, no budget suffices. Otherwise the maximum work is `min(D−J,A−q−r)`. Deduct fixed work and commit, divide by the instruction price, round down and cap at 256. The CLI reports zero for no positive budget. The ceiling assumes unchanged host bounds, port layout and communication costs.

[The Lean rules](../proofs/Rules.lean) prove the single-link equivalence, the family intersection with witnessed extremes, optimal margin, phase elimination, two-tick cost in the active region, integer price conversion, prefix cost, rollback and the handoff guard. `clockwing lean` adds deadline and workspace arithmetic and either local freshness or several link-specific results. These include the configured phase and the complete skew frontier. `Instance.ceiling` proves the exact instruction limit with freely movable phase and no other tasks, including the 256-slot cap. The general theorems do not verify the Rust implementation of the formulas.

### Independent periodic reservations

For periods P,Q, phases a,b and reserved lengths R,S, start differences have the form `b − a + mQ − nP`. By Bézout's identity these occupy one residue class modulo `g = gcd(P,Q)`. Both release counters can be advanced by whole common periods until nonnegative. Put `d = (b − a) mod g`. The closest starts on either side leave disjoint half-open windows exactly when `d ≥ R` and `g − d ≥ S`. This check is implemented and tested against finite enumeration. It assumes the host reserves each entire response slot, with no arbitrary preemption or release drift.

### Placing a task

Start at the first phase allowed by communication. For each fixed task of length b, find the candidate phase relative to that task modulo the periods' gcd g. If the combined lengths exceed g, the tasks cannot fit. Otherwise an allowed residue is in the inclusive interval from b to g minus the candidate response. Each peer outside that interval gives a minimum forward jump. Take the largest jump and recheck all peers. A peer attaining the maximum rules out every skipped point. Lean checks the individual jump lemma. The composition and binary search are Rust code tested against explicit calendars. Each search can report inconclusive after 100,000 iterations.

The reported ceiling allows the candidate phase to move while all other slots remain fixed. Shortening a candidate weakly relaxes every timing constraint. The implementation uses this monotonicity to binary search the instruction count. The result is a timing ceiling. Every update still needs new program checks.

## Trust boundary

[Rattle's verified compiler example](https://github.com/anthropics/rattle/tree/main/rattle/examples/exprc) connects a functional contract to executable behavior under a machine model. Its [threat model](https://github.com/anthropics/rattle/blob/main/rattle/docs/THREAT_MODEL.md) explicitly excludes timing and memory consumption. Clockwing uses similar source contracts and takes on an explicit timing model, with a different extent of verification.

Check the requirements first. The [source replay](origin.md) re-reads the exact source, profile and delivered binary. The verified source semantics is defined by this reader and its expansion. Review these definitions and their intended meaning. The native Rust route still trusts the compiler, linker and runtime. For deployment, review the execution engine, target model, drivers and supervisor. The [direct backend proof](refinement.md) checks a specific file against a checked listing using a restricted stack interpreter. The [independent symbolic data check](../validation/README.md) is a second implementation. A wrong listing or host assumption can lead to a proof of the wrong requirement. A general correctness theorem for every compiler input, verification of the deployed bus stack, machine-specific WCET bounds and a safety case remain open. A software fallback requires a responsive host. The separate [output guard](guard.md) moves that obligation to an independent clock and publication path. The [circuit checks](../validation/README.md#checking-the-output-guard) operate on a synchronous binary model.

## Clocked blocks

[The clock guide](clock.md) distinguishes a local snapshot offset from the timestamp of an upstream reading. On clocked tasks the finite explorer varies every offset from zero through the source limit. It quotients the two generation cells on a conforming prefix. The trace of an assertion failure puts the offset after the input values. This check covers the application state transition, including declared bounds and preconditions. Sequence faults and physical timing need separate evidence.

`Timing.lean` includes the [timer model](../proofs/Timer.lean), [block expressions](../proofs/Blocks.inc) and generated `BlocksInstance` theorems. For each delay the proof reconstructs the exact list slice. On a Boolean source and in-range state its three returned slots match the decision, count and saved timestamp. Other lemmas establish cap sufficiency, a smaller-cap failure, first qualification, the tight sustained response, the inverse duration inequality and the monitored handoff implication. The statement assumes a consistent release epoch, true offsets and a transfer within the reserved tail.

[Clocked route checks](../proofs/Weighted.inc) use a per-cell potential, an upper bound on the number of earlier scans needed to determine each relevant writer. Lean checks the concrete template for every summarized delay and checks that every allowed path is covered by the reported depth. This verifies facts about the dependency relation. The connection of the complete language and runtime to the relation remains an engineering argument. Numeric slot and source labels come from the compiler.
