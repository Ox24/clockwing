# History contracts

[Open the interactive example](https://ox24.github.io/clockwing/history.html) · [Grammar](syntax.md) · [Proof and trust boundaries](verification.md) · [Communication model](routes.md)

A result can be recent even when some of the data it uses are old. Clockwing lets you specify two separate limits. In a function, `history N` bounds how many earlier calls can affect the returned fields. In a route, `history T` limits the age of contributing samples at a node's output handoff. The first is a count. The second is a duration in microseconds.

## Declare a bound on a function

```clockwing
type Delta = int[-255..=255];

fn difference(sample: u8) -> Delta history 1
    ensures { result == sample - previous }
    ensures { after(previous) == sample }
{
    state previous: u8 = 0;

    let delta = sample - previous;
    previous = sample;
    return delta;
}

entry difference every 750us deadline 120us fresh 500us fallback 0;
```

The first call reads the initializer. On the second and later successful calls, `previous` contains the most recent successful argument, provided there was no intervening reset. The final result then depends only on the current byte and the previous one. Run the following from the source tree with a trusted compiler on your path.

```sh
clockwing eval projects/trend/difference.cw "difference(15)" "difference(255)" "difference(128)"
clockwing test projects/trend/difference.cw projects/trend/difference.cwt
clockwing verify projects/trend/difference.cw
python tools/review_library.py projects/trend/difference.cw
```

The three values are 15, 240 and −127. The last two commands use Lean to check the original program. The fixed reviewer freezes the source bytes and reads the declaration independently. It lists the checked depth for each annotated definition. The separate `entry` tells the deployment checker when to invoke the program.

Change the declaration to `history 0`. The compiler refuses it because two calls with the same argument can return different results when their old cells differ. For instance, `difference(128)` can return 128 or −127. A refusal by itself does not prove a pair of different results. This example has such a pair.

### Exact meaning

Choose any two initial memories. Run the same sequence of N + 1 argument tuples from each memory. If both executions complete all N + 1 calls successfully, the ordered writes of their **last** calls agree. The earlier returns need not agree. The initial memories need not be reachable from the declared seed.

Consequences and limits follow directly.

- `history 0` concerns one successful call. The function can still keep state. Its return value must be independent of that earlier state whenever both calls succeed.
- `history N` is an upper bound. It permits fewer dependencies. A delay line of length three may declare four.
- The two executions must agree on every argument field in the common suffix. The theorem does not equate their final cells, branch choices, admission decisions, fault status, execution time or behavior after a failed call.
- The first N calls after initialization or a fault need their own startup semantics. The initializer, state update and reset policy determine those results. A history bound by itself does not supply missing samples.
- The property covers the entire result, including structured values returned from nested instances. The bound is checked on the actual expanded instructions. No hidden buffer of past arguments is allocated.

A clause takes a [static count](syntax.md#declarations) in 0 through 16 after the optional `budget` and before any `requires` or `ensures`. It can use the size of the enclosing family. It must appear at most once. Outside the clause, `history` remains a usable identifier.

The [delay line](../projects/delay) uses `history N` for all eight lengths. `clockwing check FILE` checks every definition, including private helpers and unused sizes. `clockwing verify FILE` additionally checks the functional claims in Lean. With a host profile, the deployment checks concern the selected entry. A successful deployment check alone cannot certify a history declaration on an unrelated helper.

## How the two checkers work

The [compiler](../src/compiler/functions/horizon.rs) tracks each old state cell with a bit in a 16-bit mask. It assigns every register a set of possible old reads. Inputs and constants start empty. A selection normally takes the union of the condition and both arms. Every write contributes to the result mask. Staged assignments give each cell a mask for the previous call. Replace the result dependencies by those writer masks N times. An empty set establishes the requested bound. The diagnostic can suggest a sufficient larger bound.

The [Lean reader](../proofs/Horizon.lean) works in the other direction. Initially it assumes no old cells agree. Within each successful call it tracks which registers must agree when the argument tuples coincide. It carries the agreement flags on staged updates into the next call. The last call must write only agreeing registers. It also checks that the declaration is in range.

Both readers use one extra rule. Subtracting a register from itself always gives zero, and comparing a register with itself has a fixed Boolean result. The rule applies only to identical operands of subtraction and the six comparisons. The compiler still evaluates the original instructions, including any earlier checks. In particular it cannot remove an invalid division on the path to those operands.

[Retention.lean](../proofs/Retention.lean) proves agreement within a call and over an arbitrary successful suffix. `ClockwingHorizon.declared` connects the result to the declaration chosen during elaboration. `ClockwingHorizon.certified` derives the result for all definitions from a checked library. The generated proof exposes `LibraryProof.retained` and the fixed reviewer checks `ReviewLibrary.retained`. The theorem concerns the parsed register semantics. Use [separate delivery checks](verification.md) for a particular WebAssembly file.

Neither checker searches for all semantic identities. For example, if two different cells both receive the same old value, their next comparison for inequality is false. The analysis may retain both dependencies. In the [finite study](../research/results/retention.json) this and related cases account for 21 true claims that the checker could not establish. The 729 small programs exercise a specific grammar. The general soundness argument is the Lean proof.

## From calls to elapsed time

[The three-node example](../projects/trend) connects a 500 µs producer, a 750 µs difference function and a 1 ms classifier. A sender's phase, execution envelope, wire delay and clock uncertainty determine which generation a receiver reads. Multiplying the declared history by the receiver's period would ignore the intervening releases.

```sh
clockwing route projects/trend/trend.route
clockwing route projects/trend/trend.route --lineage projects/trend/first.trace
clockwing route projects/trend/trend.route --lineage projects/trend/second.trace
clockwing route projects/trend/trend.route --verify
```

| Event | Time | First run | Second run |
|---|---:|---:|---:|
| Generation 1 sampled | 537 µs | 0 | 255 |
| Generation 3 sampled | 1,537 µs | 128 | 128 |
| Difference handed off | 1,753 µs | 128 | −127 |
| Classification handed off | 2,515 µs | Rising | Falling |

The latest contributing byte is 978 µs old. The previous byte is 1,978 µs old and can change the decision. Both local timing and delivery can pass while a 1,977 µs age requirement fails. Each local release-to-handoff bound is conditional on the supplied host profile.

The route checker computes its own [dependency graph](../src/route/history.rs) over the compiled program. It does not substitute a programmer's `history N` declaration for the graph. The graph can retain extra dependencies, including a cancelled register. A cycle that keeps a sample indefinitely can prevent a finite age certificate. A rejected limit indicates that the analysis cannot certify the bound. The [external example proof](../projects/trend/Trend.lean.inc) additionally establishes which samples are received and shows that changing only the older one changes this program's answer. That last claim is stronger than observing a conservative graph dependency.

### What the CSV records

`--lineage` starts with the existing eleven `--replay` columns. It appends the following fields.

| Column | Meaning |
|---|---|
| `read_us`, `handoff_us` | Simulated read instant and publication instant of this job |
| `oldest_input`, `newest_input` | Extreme generation numbers that can contribute to the output through values, branch predicates or private state |
| `oldest_age_us`, `newest_age_us` | Handoff time minus the corresponding original source read time |

The [trace implementation](../src/route/lineage.rs) joins both branches, even if a particular input selects only one. The endpoints can overestimate the actual dependencies and omit holes between generations. A dash means no sampled ancestor. Constants, initial cells and fallback values carry no generation. A fault clears the retained markers with the instance. The columns track the output's data dependencies, not all inputs influencing the status. A trace describes one execution.

### What a certificate checks

`clockwing route FILE --lean` prepares a proposal. Given the proposal, `clockwing route FILE --check Route.lean` first compares it with a new certificate from the selected inputs. The checker uses the regenerated text. The theorems quantify over integer releases for the route parameters, dependencies and encoded operations, subject to the transport and clock assumptions. This is separate from authentication of a complete source tree. No CSV file is a proof input.

Use `python projects/trend/check.py --cli clockwing --proof` in a trusted checkout to check the specific application requirement. It combines source proofs, the independent trend specification, a concrete delivery schedule and a changed threshold. `clockwing system projects/trend/shared.cws --verify` checks an alternative processor deployment. Combining the two deployments requires a new composition argument.

## Recovery

A missing message breaks the hypothesis of uninterrupted successful delivery. The [loss trace](../projects/trend/lost.trace) demonstrates a sequence error, a reset, an invalid downstream input and a later successful result. In the original example zero is the comparison baseline after reset. The [restart program](../projects/restart) instead uses an optional byte. It waits for two live samples and keeps `Trend.Unknown` distinct from the separate fault code. Test the chosen policy with the actual application requirement before relying on any output.

These examples are research artifacts with simulated inputs. No physical target, real-time operating system, communication fabric or safety mechanism has been validated by these checks.
