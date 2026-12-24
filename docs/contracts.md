# Does the contract determine the result?

## Specifying a function

In [maximum.cw](../programs/maximum.cw) the return value is both an upper bound and a member of its input array. The implementation uses comparisons. The two postconditions contain no algorithm.

```text
ensures { all x in xs { x <= result } }
ensures { any x in xs { x == result } }
```

To see why both clauses matter, take `[8, -3, 5, 2]`. An upper bound alone admits 8 and 9. Requiring that the answer occur in the array rules out 9. Two permitted results must each be no smaller than the other. The full contract determines the answer for every array.

```sh
clockwing contract programs/maximum.cw --call 'maximum([8, -3, 5, 2])' --candidate 9
clockwing contract programs/maximum.cw --require-unique
python tools/review_contract.py programs/maximum.cw
```

The first command reports `Excluded at line 3` for one proposed answer. The next two check uniqueness for every admitted input. With `--call`, use an ordinary function call and a typed return literal. This works for libraries too. The checker evaluates the implementation from the initial state, keeps the proposed next state fixed and tests the replacement return against all obligations. Matching one proposal does not establish uniqueness.

The lower-level form `--case '8,-3,5,2' --candidate 9` can test a specific complete assignment even when enumerating all alternatives would exceed 4,096 rows. List the returned scalars first, then all next-state cells in declaration order. The case lists arguments, then old state. Boolean values use 0 and 1. These checks use the packed representation, including data behind an absent option or inactive enum case.

Save a copy as `upper.cw` and remove the second clause. The program still computes the same result. Prove that the specification allows the alternative.

```sh
clockwing contract upper.cw --case '8,-3,5,2' --candidate 9
clockwing contract upper.cw --verify
python tools/review_contract.py upper.cw --case '8,-3,5,2' --alternative 9
```

Both proof routes check a feasible initializer and the implementation's conformance separately. For uniqueness, [the sufficient condition](../proofs/Contract.lean) can drop internal assertions and intermediate arithmetic restrictions and retain the output and state ranges and postconditions. This enlarges the set of candidate assignments. Uniqueness over the larger set implies uniqueness over the original set. In the other direction, a claimed alternative must satisfy every original constraint. The [regression test](../tools/test_contract_review.py) checks that the full specification refuses the same alternative.

## Optional values and their representation

[The search function](../programs/search.cw) either returns the first matching index or returns `none`. When the key is missing the contract determines one result. In memory an optional index also has a payload slot. If the absent tag is zero, every in-range payload represents the same source value.

```sh
clockwing contract programs/search.cw --finite
clockwing contract programs/search.cw --require-unique
clockwing contract programs/search.cw --packed --verify
python tools/review_contract.py programs/search.cw
python tools/review_contract.py programs/search.cw --packed --case 0,0,0,0,5 --alternative 0,3
```

Exhaustion visits 32,768 inputs and eight stored results per input. It finds 90,392 permitted assignments. A missing key occurs in 8 × 7⁴ inputs, each with three additional permitted encodings. Each input has exactly one source result. Both proof routes establish the same distinction. For that missing key, the implementation stores `0,0`. The contract also permits `0,3`. Both decode to `none`. A different **present** index would have to satisfy the search conditions, including the requirement that there be no earlier match.

The reader records the chain of enclosing presence flags for each stored scalar. A tag is gated only by outer flags. For comparison, a scalar whose chain contains a zero projects to zero. The tag is also compared, so `some(0)` still differs from `none`. A sibling field never inherits the chain from the preceding field. When `--state` is selected, the rule also applies to every private next-state cell.

Both proof routes build an untrusted tree of scalar fields, products and optional values. Lean checks the tree against the source reader's writer order and the enclosing tags of every field. The [projection theorem](../proofs/Projection.lean) connects the comparison to recursive value equality for every pair of assignments. The [negative checks](../tools/TestProjection.lean) omit, duplicate and reorder fields or try to hide one under the wrong flag. The source reader's interpretation of the original type declarations remains a trust boundary.

Projection changes only the comparison. The checker still verifies the complete, unprojected assignments and holds the exact input and old state fixed. It makes no claim that two distinct encodings of an input give identical behavior. Packed mode concerns declared writers, excluding padding and unrelated guest memory. A file proof covers the bytes produced by one implementation even when the specification allows other encodings.

A small exhaustive example illustrates the distinction.

```clockwing
fn keep(x: bool??) -> bool??
    ensures { result == x }
{
    return x;
}
entry keep deadline 3ms fallback none(bool?);
```

Run `clockwing contract keep.cw --finite` on this file. The eight representations form classes of sizes 4, 2, 1 and 1. Across 64 pairs there are 22 permitted assignments, one return value per input. The [regression tests](../tests/contract.rs) extend the check to three nested tags, records, stateful instances and records with ordinary fields named `present` and `payload`.

## Cases with data

[Transfer](functions.md#return-a-reason-for-refusal) returns `Reply.Balance(n)`, `Reply.Need(missing)`, `Reply.Full` or, on a runtime fault, `Reply.Unavailable`. A normal refusal preserves the old balance. Only a successful invocation participates in this contract. The timed check also covers the fault path.

A request occupies three signed 32-bit words. Its tag selects `Take` (0), `Give` (1) or `Read` (2). The remaining words hold the two possible amounts, each in 1 through 3. Every field must be in range on input, including a field inactive for that tag. There are 27 encodings of seven requests. The four possible balances give 108 contexts. A reply uses a tag, a balance and a missing amount. With four choices of next balance, each context has 4 × 4 × 3 × 4 = 192 assignments.

```sh
clockwing contract programs/credit.cw --state --finite
clockwing contract programs/credit.cw --state --require-unique
clockwing contract programs/credit.cw --case '0,1,1,1' --candidate '0,0,2,0'
clockwing contract programs/credit.cw --packed --verify
python tools/review_contract.py programs/credit.cw --state
python tools/review_contract.py programs/credit.cw --packed --case '0,1,1,1' --alternative '0,0,2,0'
```

Of 20,736 assignments, 504 satisfy the contract. Every context determines a unique **reply and next balance**. For example, `0,1,1,1` means `Take(1)` from balance 1. The implementation returns the words `0,0,1` and writes balance 0. Changing the third word to 2 also satisfies the specification. Both mean `Reply.Balance(0)`. A requirement on all bytes of an external protocol needs its own representation rule. Do not rely on source equality to hide data from a receiver that can inspect the bytes.

[Variants.lean](../proofs/Variants.lean) checks that construction recovers the original tag and value and that each pattern binds exactly when the case has data. [Projection.lean](../proofs/Projection.lean) checks how nested fields contribute to equality. The guard for each field tests all its enclosing tags against their own case numbers. This also handles a case numbered zero, an option inside a case and a case inside an option. A missing writer or an incorrect guard invalidates the layout check.

## Composing stateful results

A child’s correctness does not prescribe what a caller returns. The [motion program](../programs/motion.cw) uses two named steps. Its own postcondition requires the return record to contain the two step results in the right fields.

```sh
clockwing contract programs/motion.cw --call 'motion(Point {x: 2, y: 3})' --candidate 'Motion {dx: 4, dy: 8}'
clockwing contract programs/motion.cw --state --require-unique
```

The first command reports `Excluded at line 17`. Removing just the parent’s clause allows this alternative while leaving both child specifications intact. The second command requests uniqueness of all returned scalars and all state updates. Its scope is the declared step wiring. A wrong connection to the caller’s inputs is a separate defect. Compare with [the history tests](../programs/motion.cwt).

## Specifying a state transition

[Interactive example](https://ox24.github.io/clockwing/core.html#contracts) · [Thermal](../examples/thermal.cw) · [Full specification](../paper/examples/complete.cw) · [Lean definitions](../proofs/Contract.lean) · [Experiment](../research/results/contracts.json)

A passing implementation can leave important decisions unspecified. Consider a fan that switches on at 65, off at 55, and holds its previous setting in between. Thermal has one postcondition.

```text
ensures temp < 65 || result(fan)
```

It requires cooling in the hot range. A controller that always runs the fan also meets this requirement. At 60 with the fan previously off, the actual controller chooses off. The contract still permits on.

## Inspect one case

Use a native kit in an isolated test environment with simulated I/O. Run the commands from the kit root. For a checkout, replace `./clockwing` with `cargo run --`. The [browser example](https://ox24.github.io/clockwing/core.html#contracts) performs this calculation locally.

```sh
./clockwing contract examples/thermal.cw --case 60,0
./clockwing contract paper/examples/complete.cw --case 60,0
```

The table shows the two results for each candidate pair. One pair is computed by the program. Other permitted pairs show a choice in the specification. An excluded row identifies the first failed condition for that candidate.

| Command | Next memory | One clause | All four |
|---|---|---|---|
| Off | Off | Program | Program |
| On | Off | Permitted | Violates the hold rule |
| Off | On | Permitted | Violates the memory rule |
| On | On | Permitted | Violates the hold rule |

The complete task defines `mid` before the writers. Its four postconditions specify both values.

```text
let mid = temp > 55 && temp < 65
next on = run
write fan = run
ensures temp < 65 || result(fan)
ensures temp > 55 || !result(fan)
ensures !mid || result(fan) == on
ensures result(on) == result(fan)
```

There are 166 integer temperatures and two possible old states. The three temperature rules determine the command in all 332 contexts. Without the last rule, either value may be stored even when only one command is permitted. An incorrect stored value can change the next command in the middle range.

| Rules in force | Permitted assignments across 332 contexts | Contexts with a choice of command | Contexts with a choice of command or next state |
|---|---:|---:|---:|
| Hot | 1,084 | 210 | 332 |
| Hot, cold, hold | 664 | 0 | 332 |
| All four | 332 | 0 | 0 |

## Check all admissible contexts

```sh
./clockwing contract examples/thermal.cw --finite
./clockwing contract paper/examples/complete.cw --state --finite
./clockwing contract examples/thermal.cw --verify
./clockwing contract paper/examples/complete.cw --state --require-unique
```

The last two commands require Z3 4.15.3 and Lean 4.19.0. Place `--state` after the source path to include every next-state cell. Add `--packed` to compare all stored payloads. These flags precede the mode.

| Mode | Result | Limits |
|---|---|---|
| `--case VALUES` | All assignments at one context, including the program row | Up to 4,096 assignments and 1 MiB of text |
| `--finite` | Enumerate contexts and assignments until a difference, a failed obligation or full agreement | At most 500,000 evaluations. A difference found early says nothing about conformance elsewhere. |
| No mode | Ask Z3 for an alternative and replay any concrete result | Relies on the translation and solver. The output names changed writers and source lines. |
| `--smt` | Raw second query asking for a difference | Assumes feasibility and conformance were checked separately. A bare unsatisfiable result is insufficient. |
| `--lean` | Generate a standalone Lean proof proposal | Generation runs Z3. It does not check the proof. |
| `--verify` | Check a proof of agreement or a proof of a difference against the source bytes | Both are conclusive answers and return success. |
| `--require-unique` | Require a Lean proof of agreement for automated builds | A verified alternative, failure or inconclusive result gives a nonzero exit code. |
| `--check FILE` | Regenerate the proof, compare the bytes after CRLF normalization, then check the regenerated proof | Solver versions can select different witnesses. Supplied proof text is never executed. |

A nonzero exit code can also signal syntax, precondition, solver, proof or resource failures. See the diagnostic before drawing a conclusion. A solver timeout, an abandoned enumeration and a tactic failure establish neither agreement nor a counterexample.

For `--case` give the snapshot offset in microseconds first **only for clocked tasks**, then inputs in declaration order, then old state in cell order. Use comma-separated integers with `0` and `1` for Booleans. Output columns come first in declaration order, followed by every next-state cell in cell order. This includes block cells and implicit timer or edge cells. The diagnostic for a wrong field count lists the required names. A clocked task's host bookkeeping is outside this vector.

## Review a claim without the compiler

Use Python 3.11+, Lake and Lean from a trusted checkout or native kit. The reviewer reads one source file. To review a counterexample, supply the context and a complete alternative in the order above. To require agreement, omit the two lists.

```sh
python tools/review_contract.py examples/thermal.cw --case 60,0 --alternative 1,0
python tools/review_contract.py paper/examples/complete.cw --state
```

The first command proves the program chooses a different output under exactly those conditions and both assignments satisfy the specification. The second requires a result and proves agreement of all permitted assignments, including state. Add `--json` for the source digest, byte count, scope and theorem name.

The reviewer tries an initial offset of zero and an input tuple with each value as close as possible to zero. A precondition can exclude this sample. Use `--initial` to supply an admissible input with the offset first for clocked tasks. Old state at initialization always comes from the source. For a leading negative value, use the form `--case=-5,0`. A witness at a declared state may be unreachable. Use `prove` separately to explore reachability.

[The driver](../tools/review_contract.py) freezes the source bytes and selects a [fixed proof](../tools/ReviewContract.lean) with one of two endings. It does not read an author-supplied Lean script. No Rust executable, external solver, target profile or WebAssembly runtime is involved. The driver accepts only the expected theorem names and standard Lean axiom dependencies. Trust still includes the review package, its library and reader, Lean and the local execution environment.

## What the proof means

Fix a decoded input image, any clock offset and all old state. A context is admissible if it meets the declared ranges and task preconditions. For an admissible context, run the unmodified expressions. When testing alternatives, replace the value stored at **every** task output and next-state writer with an independent, in-range choice. Recompute the dependent expressions, including all `result` references. Keep the range and arithmetic checks, assertions, caller obligations and postconditions. A `let` or exported block value remains its defining expression.

The proof has three parts.

1. Lean reads the source, checks layout and state isolation and exhibits an admissible input at initialization. The implementation satisfies its obligations for every admissible context over declared ranges.
2. The actual result therefore belongs to the relation for each such context. This prevents a contradictory relation from establishing agreement by having no results.
3. For each fixed context, all permitted assignments agree on the observed writers, or a particular pair disproves agreement. By default the comparison observes the projected output values. Use `--state` to include next state. Use `--packed` to compare every observed writer without projection. All writers can vary together during the search.

The Lean definition quantifies over two arbitrary assignments. Z3 can search for just one alternative to the program because the program is already a permitted assignment. A reported difference includes a concrete program row and a legal alternative. The [source semantics](../proofs/Clockwing/Semantics.lean) are also used by the normal verification path.

## Limits of this result

This question concerns one successful source reaction under the chosen expressions. Changing `temp >= 65` to `temp >= 64` and using `ensures result(fan) == run` plus `ensures result(on) == run` determines both results. At 64 with the previous fan off it still violates the intended rule. Use requirements independent of implementation aliases and test the boundary cases.

An allowed choice can be deliberate, especially for private state. The analysis covers declared states, including unreachable ones. It does not decide which future input sequences are possible, whether another implementation would be appropriate, or whether the behavior matches a physical requirement. A rejected input takes the fault path. Use the [file proof](origin.md) for executable behavior and the [system theorem](systems.md) for handoff by every deadline, including fault responses. Timing also needs validated platform bounds.

[IronSpec](https://www.usenix.org/conference/osdi24/presentation/goldweber) studies tests and mutations of specifications. [specdet](https://github.com/q5438722/spec-completeness-checking) checks observational determinism for contracts in Verus. [Kind 2](https://arxiv.org/abs/2205.09082) addresses the separate question of contract realizability. Clockwing checks a particular stateful source program and makes the choice of observable state explicit.
