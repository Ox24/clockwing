# State invariants

[Interactive guide](https://ox24.github.io/clockwing/invariants.html) · [Programs](../projects/rolling) · [Source theorem](../proofs/Invariants.lean) · [Guest theorem](../proofs/Clockwing/GuestState.lean) · [Release roadmap](roadmap.md)

An invariant is a condition on an instance’s persistent state. Put it immediately after the `state` declarations. The body may temporarily violate the condition while it computes. The initial values and the complete set of staged writes must satisfy it.

```clockwing
fn rails(bit: bool) -> bool
    ensures { result }
{
    state positive: bool = false;
    state negative: bool = true;
    invariant { positive != negative }

    let valid = positive != negative;
    positive = bit;
    negative = !bit;
    return valid;
}

entry rails sporadic 5ms deadline 200us fallback false;
```

The two cells have four combinations in their declared types. Only `(false,true)` and `(true,false)` satisfy the invariant. The original [unannotated program](../projects/window/rails.cw) cannot establish `ensures { result }` on the other two combinations. No sequence from initialization reaches either one. The [annotated version](../projects/rolling/rails.cw) explains why they may be excluded and proves that neither assignment introduces them.

```sh
clockwing check projects/rolling/rails.cw
clockwing trace projects/rolling/rails.cw 'rails(true)' 'rails(false)'
clockwing verify projects/rolling/rails.cw
python tools/review_library.py projects/rolling/rails.cw
```

## Meaning of a declaration

For an owner with state `s`, let `I(s)` be the conjunction of its declarations. Let `P(a,s)` include input ranges, valid state representations, the entry clauses of the owner and all its children, and the function’s explicit preconditions. For each admitted pair let `U(a,s)` be the simultaneous state update. The proof obligations are as follows.

1. **Initialize.** Evaluate `I` on the declared seeds. Reject a false result during `check`. The source verifier additionally requires an admissible call from initialization. An impossible precondition cannot establish a vacuous proof.
2. **Preserve.** Assuming `P(a,s)`, prove all ordinary obligations and `I(U(a,s))`. This covers every permitted combination of old cells, even unreachable ones. A failed proof attempt can be inconclusive. A concrete transition out of the set disproves induction.
3. **Publish or reset.** A successful call commits the checked staged writes together. A detected fault discards them, restores all seeds and returns the fallback with a fault code. In the closed guest model the invariant also holds between preparation and completion, when the previous state is still published.
4. **Repeat.** After any finite sequence of calls, the next entry check holds for every new input. The caller must still meet the declared preconditions, release policy and I/O contract. An invariant cannot guarantee progress if the host stops scheduling the guest.

A predicate may use the owner’s private cells, its size parameter, visible constants and typed builtins. Record fields, enum tags, optional values and reductions over arrays work as in other expressions. The result must be Boolean. It cannot depend on arguments, body variables, `result`, `after`, children’s cells or calls to user functions. Each invocation of `step` has its own persistent cells. The [ownership check](../proofs/Isolation.lean) only allows a child to introduce an entry assumption when it has a matching invariant check before that same instance finishes. A requirement on a child’s input remains an obligation of the caller. A caller inherits the checks of every nested instance. Repeated clauses form a conjunction. A declaration requires at least one local cell. Elsewhere `invariant` remains available as an identifier.

| Construct | Responsibility |
|---|---|
| `requires` | The caller supplies admissible values. A failed nested requirement is a failure of the calling function. |
| `invariant` | The owner and its initializers establish the predicate for successive calls. |
| `assert` | A fact must hold at this point on the active path. It can narrow the range of a value. |
| `ensures` | The result and the new state must satisfy the promised relation to the inputs and old state. |
| `history N` | Two successful runs on equal arguments for the last `N+1` calls must end with equal return fields. This is a separate, conservative dependency check. |

During `trace`, `invariant` reports the entry test and `preserve` the proposed update. At the guest boundary an invalid entry predicate is a precondition fault. Breaking a predicate at commit is a postcondition fault. Normal verified calls from initialization cannot introduce either failure in this model. A failed ordinary precondition, invalid input, sequence error or late publication can still cause a reset. Memory corruption and a faulty host lie outside the theorem.

## Which theorem to check

| Command | Evidence |
|---|---|
| `clockwing check FILE` | Type and resource checks on every definition. Concrete initial state checks. No proof of preservation. |
| `clockwing explore FILE FUNCTION` | Bounded enumeration of declared inputs and old cells. A small exhaustive run can distinguish a bad transition from a failure reachable from initialization. An incomplete search is inconclusive. |
| `clockwing verify FILE` | `LibraryProof.verified` and `LibraryProof.invariants` cover all definitions, sizes and private helpers. Z3 searches for violations and an initial witness. Lean checks the source, witness, contracts and induction. |
| `python tools/review_library.py FILE` | A separate parser and fixed Lean script establish `ReviewLibrary.invariants` without the compiler or solver. Supply an admissible initial example when zero is excluded. |
| `clockwing verify FILE HOST` or `clockwing attest FILE HOST GUEST` | `Origin.from_source` connects the selected entry to the profile and exact file. `Origin.invariants` establishes the predicates in the stored state after every finite history of calls to that decoded guest. |
| `python tools/review.py FILE HOST GUEST` | Independent checks of all three byte strings, including `Review.invariants`. Neither reviewer trusts a proof text supplied with the file. |

The two source readers independently produce pairs of instruction numbers. For each pair, the [proof checker](../proofs/Invariants.lean) reads the entry predicate over old cells and the exit predicate over staged cells. It requires the two expressions to be equal after replacing corresponding reads by the same cell index. A missing expression, an input-dependent expression or a second writer to a cell cannot serve as evidence. Initialization is checked independently of the compiler’s evaluation. The [guest proof](../proofs/Clockwing/GuestState.lean) connects the mathematical updates to successful stores in the 32-bit guest, proves fallback agreement with initialization and lifts these facts to arbitrary finite histories. This includes failed calls and unfinished transactions. Byte equality and the decoding proof tie the conclusion to the supplied executable.

The timing model charges both copies, including operations on inactive paths. A narrower value range can change the instructions that follow. Compare the actual listings for a particular program and repeat admission after any change. Proof scripts depend on the exact checker revision. Regenerate proposals with a trusted compiler and keep older proof files with their matching release.

## A rolling sum

[Open the example](https://ox24.github.io/clockwing/editor.html?example=rolling) or read [rolling.cw](../projects/rolling/rolling.cw). A subtraction drops the oldest sample and an addition incorporates the current one. The cache and the array have individually legal ranges even when they disagree.

```clockwing
// Cache a running total while keeping the newest sample in slot zero.
fn rolling[N in 2..=4](sample: u8) -> int[0..=(255 * N)]
    ensures { result == sample + sum i in 0..(N - 1) { samples[i] } }
    ensures { after(total) == result }
    ensures { after(samples)[0] == sample }
    ensures { all i in 1..N { after(samples)[i] == samples[i - 1] } }
{
    state samples: [u8; N] = [0; N];
    state total: int[0..=(255 * N)] = 0;
    invariant { total == sum i in 0..N { samples[i] } }

    let updated = total - samples[N - 1] + sample;
    let capacity = 255 * N;
    assert updated >= 0 && updated <= capacity;
    total = updated;
    for i in 1..N {
        samples[N - i] = samples[N - i - 1];
    }
    samples[0] = sample;
    return total;
}

entry rolling[4] every 500us deadline 126us fallback 0;
```

The assertion narrows `updated` to the range of the size-specific accumulator. The invariant makes that assertion provable. The four postconditions specify both the returned sum and the exact shift. An implementation that clears the whole buffer on input zero can maintain the invariant while returning the wrong answer.

| Bytes | Persistent cells | With invariant | Without invariant | Response with invariant |
|---:|---:|---:|---:|---:|
| 2 | 3 | 34 ops | 28 ops | 98 µs |
| 3 | 4 | 41 ops | 33 ops | 112 µs |
| 4 | 5 | 48 ops | 38 ops | 126 µs |

Each row specializes the entry to that size. The [example profile](../profiles/local.host) adds 10 µs release jitter, 10 µs fixed work, 2 µs per instruction and 10 µs to commit. For four samples, the unannotated program has a 106 µs cost bound but fails functional verification. The annotated program meets a deadline of 126 µs exactly. A 125 µs deadline is rejected. The workspace remains 1,280 bytes inside a fixed guest page. Engine, host and device storage are separate. The prices are hypothetical.

The [external requirement](../projects/rolling/Behavior.lean.inc) proves that the four-byte program accepts every finite sequence of bytes from any seeded store and returns the recomputed sum on each call. Its `four_calls` theorem shows that the fourth reply depends only on those four bytes. Adding `history 3` to this implementation still fails the structural analysis because it follows the cache around a cycle. The stronger semantic proof and the automatic check have different scopes.

## Finite study

The [experiment](../research/invariants.mjs) tests all 729 total transition functions from three states and one Boolean input back to the same three states. For each function, it tries all four subsets containing initial state 0. For a proposed set `S` the oracle checks every edge leaving a member of `S`. It separately enumerates all two one-bit and four two-bit words. A shortest path to the first outside state cannot repeat an inside state, so two calls suffice for any proper subset here.

| Permitted set | Inductive | Reachable failure | True from initialization only |
|---|---:|---:|---:|
| {0} | 81 | 648 | 0 |
| {0, 1} | 144 | 540 | 45 |
| {0, 2} | 144 | 540 | 45 |
| {0, 1, 2} | 729 | 0 | 0 |
| **Total** | **1,098** | **1,728** | **90** |

For a set of size `k`, exactly `k^(2k) × 3^(6−2k)` tables are closed. For either two-element set, keeping the second allowed state unreachable forces both transitions from 0 to return 0. Five of the nine pairs leaving the second state violate the predicate, and the outside state has nine possible pairs, giving 45 cases. Among the 1,728 failures, 1,458 occur on the first call and 270 first occur on the second.

Native and browser checks agreed on all 2,916 programs. The [independent Lean evaluator](../tools/ReadInvariants.lean) compared every permitted transition, replay location and guest encoding. This comparison uses ordinary evaluation. The general theorems and selected examples are checked by the Lean kernel separately. The [record](../research/results/invariants.json) also covers 58,320 calls to the compiled guests. A previously detected postcondition violation takes precedence over a late handoff.

```sh
node research/invariants.mjs --check
python tools/test_invariants.py
```

Use `--kit` with either command in a native distribution. The finite family is small enough to classify exactly. Its proportions do not estimate the frequency of these outcomes in applications.
