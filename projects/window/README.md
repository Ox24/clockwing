# From a failed proof to a regression test

[Open the exercise](https://ox24.github.io/clockwing/editor.html?example=window) · [Language guide](../../docs/functions.md) · [Independent check](../../docs/verification.md#check-a-counterexample)

A function should return `true` exactly when its last three inputs, including the current one, were all `true`. Before the first call the two stored bits are false. The [first implementation](broken.cw) reads both stored bits but forgets the current one.

Run these examples from a trusted checkout or native kit with `clockwing` on your path. Use simulated inputs only. [Read the research preview notice](../../README.md#clockwing) before executing code.

## Capture the failure

```sh
clockwing explore projects/window/broken.cw --save-case failed.cwt
```

This command **exits with status 1**. It finds a violation on line 2 at instruction 10, counting from zero. The old bits are both true, and the argument is false. Starting with two false bits, the search needs two earlier calls to reach those cells. Only a replay of the saved text can confirm that this is a real test. A pre-existing file is never overwritten.

The file is identical to [sequence.cwt](sequence.cwt).

```clockwing
// push · postcondition of push at line 2 · slot 10
test replay_2_10 {
    accept push(true);
    accept push(true);
    accept push(false);
}
```

Each `accept` demands a successful call. The test deliberately says nothing about the exact return values. Clockwing has found a bug. It has no authority to invent an expected result.

In the editor, choose **Explore inputs** and **Add to tests** or download the `.cwt` file. Change `let hit = older && recent;` to `let hit = older && recent && bit;` and run the tests again. Editing the source invalidates the displayed counterexample.

## Verify the failure independently

Run the following commands separately. The test fails at the third call with `Postcondition`. The next two commands should succeed because they are checking a claim about a **violation**.

```sh
clockwing test projects/window/broken.cw failed.cwt
clockwing refute projects/window/broken.cw failed.cwt
python tools/review_case.py projects/window/broken.cw failed.cwt --expect push 10
```

The last command needs Python and Lean. The fixed reviewer reads only the program and test as data. It derives the function, checks initialization and both successful calls, then finds the first broken obligation in the admissible final call. It does not need the compiler, Z3 or a proof supplied by the program author. A different program may have a different instruction number. Capture a fresh case for it.

## Test the repair and the requirement

```sh
clockwing test projects/window/fixed.cw failed.cwt
clockwing test projects/window/fixed.cw projects/window/results.cwt
clockwing verify projects/window/fixed.cw
clockwing contract projects/window/fixed.cw --finite
clockwing contract projects/window/fixed.cw --state --finite
```

The [repair](fixed.cw) passes the regression. The nine value checks in [results.cwt](results.cwt) ask a different question. Three consecutive true inputs must produce `false, false, true`. A gap must restart the count.

Try changing the assignment `older = recent;` to `older = false;` in a copy of the repair. This version passes the regression and its own output contract for every declared input and prior state. It fails the third value check. The output clause determines the current result but places no restrictions on either stored bit. Across the eight contexts it permits 32 assignments of output and next state.

The [complete contract](specified.cw) also says how to advance the history. In a postcondition, a state name refers to the previous value. `after` refers to the staged replacement.

```clockwing
ensures { after(older) == recent }
ensures { after(recent) == bit }
```

```sh
clockwing contract projects/window/specified.cw --state --require-unique
clockwing verify projects/window/specified.cw profiles/local.host
```

These clauses leave eight permitted assignments across eight contexts. Uniqueness alone cannot say whether the specification is right. [Behavior.lean.inc](Behavior.lean.inc) defines the sequence of answers independently. Its `every_history` theorem covers every finite sequence of valid bits from the declared seed. [Mutant.lean.inc](Mutant.lean.inc) proves that the edited function satisfies its own weak contract yet violates that sequence specification.

Use `python tools/test_case_review.py -v` in a trusted checkout after a release build, or add `--kit` in a native kit. The tests reproduce the failure, the mutation and the independent proofs. Run them with the [pinned tools](../../README.md#build-and-reproduce).

## A failure that cannot occur from initialization

The [dual-rail function](rails.cw) keeps a bit and its complement. It promises that its previous pair is valid. The assignment `(0, 0)` violates the promise and lies inside the declared ranges. It cannot occur from the initial pair `(0, 1)`. Every update writes `(bit, !bit)`.

```sh
clockwing explore projects/window/rails.cw --save-case unreachable.cwt
clockwing prove projects/window/rails.cw
```

The first command reports a violation and creates no file. The second visits two reachable states and four transitions without finding a failure. [Rails.lean](Rails.lean) checks both statements from the program bytes. It refutes the universal library claim and proves that no test bytes can reproduce a failure from the declared seed. The proof covers every finite Boolean input sequence. Change `negative = !bit;` to `negative = bit;` and the failure becomes reachable in two calls. The reviewer tests above check the proof and this negative control.

## Recheck the deadline

Both versions request a sporadic entry, at least 5 ms apart, with a 200 µs deadline. Under the [hypothetical host](../../profiles/local.host) the model charges 10 µs each for jitter, fixed work and handoff, plus 2 µs per expanded instruction.

| Program | Instructions | Response bound | Deadline margin |
|---|---:|---:|---:|
| [Output clause](fixed.cw) | 12 | 54 µs | 146 µs |
| [Output and stored bits](specified.cw) | 16 | 62 µs | 138 µs |

A deadline of 60 µs admits the first and rejects the second. Recheck the complete entry and actual guest after changing a contract. A failed timing check does not create a functional regression file. These bounds depend on the assumed service, resource and cost model. They are not measurements of a real machine.
