# Follow a sample through a multi-rate route

A probe runs every 500 µs, a filter every 750 µs and a fan controller every 1,000 µs. The filter averages the current reading and its previous reading. The newest sample can be **922 µs** old by the time the fan command is handed off. The earlier reading can be **1,922 µs** old. Which limit should the engineer put in the requirements? Clockwing lets them specify both.

[Explore the phase map](https://ox24.github.io/clockwing/route.html) · [Run the lost-packet case](https://ox24.github.io/clockwing/route.html#loss) · [Inspect the three programs](../networks) · [Read the four-page note](../output/pdf/clockwing-routes.pdf)

## Run it

Use the 0.2.0 CLI. In a checkout, replace `clockwing` with `cargo run --`. The first three commands work without a solver. The fourth emits a standalone proof in UTF-8. The last checks the local tasks and the entire route using Lean 4.19 and Z3.

```sh
clockwing route networks/cooling.route
clockwing route networks/cooling.route --replay networks/temperatures.trace
clockwing route projects/trend/trend.route --lineage projects/trend/first.trace
clockwing route networks/cooling.route --sweep > phases.csv
clockwing route networks/cooling.route --lean > Route.lean
clockwing route networks/cooling.route --verify
```

Two negative examples exit with an error. In `networks/ambiguous.route` the allowed wire delay makes the generation uncertain. In `networks/tight.route` the fan has a 1,850 µs history limit. All three local analyses still pass. The reference phases miss the history limit by 72 µs. In copies of the filter and fan profiles, change the phases to 164 and 298 µs. The bounds fall to 810 and 1,810 µs.

## A route is a file of assumptions

```text
node sensor.cw sensor.host 3
wire 20 80
node filter.cw filter.host 3 history 1250
wire 20 80
node fan.cw fan.host 3 history 1940
```

- A node is a task file, a local [profile](verification.md#timing-assumptions) and a bound on the magnitude of its clock error relative to a common reference. A receiving node may add `history` followed by a positive upper age in microseconds. The file names are relative to the route directory and contain no spaces. Read only trusted local route files. A route instructs the CLI to read the listed files.
- Each task has a distinct name, one input and one output. The output must match the next input's type and fit its range. Each host has a separate execution resource. The profile's `links` list is empty and `skew` is zero. The route supplies its own clock envelopes and replaces local sampling with reception. The analyzer additionally requires the response plus twice the release uncertainty to fit a period.
- A wire gives minimum and maximum times from upstream handoff to downstream visibility. A mailbox retains the highest delivered generation. An arrival on the read tick is visible. An obsolete packet arriving late cannot replace a newer generation. Use a supervisor with generation, session, health and clock checks. A FIFO queue requires a different analysis.
- Programs and time units follow [the language guide](language.md). Integers are in microseconds. The route supports 2–32 nodes in a line. Each link has one producer. A join of several producers with one common period is a separate [profile mode](verification.md#one-shared-period-one-intended-generation-per-input).

## Why a release has one source

Write `P` for a sender period, `a` for its phase, `S` for its clock uncertainty and `R` for its full response, including jitter and handoff. Its delivery latency is between `l` and `u`. A receiving job has nominal release `x`, uncertainty `E` and start jitter `J`. For each job select

```text
k = floor((x − E − a − S − R − u) / P)
s = a + k P
```

The chosen generation must already be present at the earliest read. Its successor must still be absent at the latest read.

```text
s + S + R + u       ≤ x − E
x + E + J           < s + P − S + l
```

The first line holds by construction. If the second fails, a different generation can be read under other allowed delays. This analysis insists on deterministic sample identity. A task that tolerates either sample might work with weaker conditions.

For each prefix take the least common multiple of its periods. Trace each sink job in one such interval backwards by the selection rule. Shifting every release by that interval shifts every selected sender by the same amount. The resulting maximum covers all integer jobs, including those referring to a negative index in the previous interval. A cold host must mark unavailable generations invalid. It must never invent pre-start samples.

The newest-sample bound is the latest sink handoff minus the earliest possible source snapshot. It accounts for the two endpoint clock errors once. Intermediate clock errors constrain the allowed selections. Once a generation is fixed, its nominal time is shared by the adjacent links.

## Where the other millisecond comes from

The filter may skip a probe job. At the reference phases its output used by fan job 2 combines probe jobs 3 and 1. Those probes have nominal times 1,540 and 540 µs. Fan job 2 has a nominal release at 2,410 µs, and its latest handoff is 2,459 µs. With 3 µs of source uncertainty the two age bounds are 922 and 1,922 µs.

| Fan job | Filter job | Current probe | Earlier probe | Current age (µs) | Earlier age (µs) |
|---:|---:|---:|---:|---:|---:|
| 0 | 0 | 0 | −2 | 422 | 1,422 |
| 1 | 1 | 1 | 0 | 922 | 1,422 |
| 2 | 2 | 3 | 1 | 922 | 1,922 |

The [history analysis](../src/route/history.rs) follows the inputs used by the output expression. An old cell leads to its writer one release earlier. A select includes its condition and both arms. Literal seeds add no sample. The analyzer visits at most 16 prior states. If a cycle remains reachable, the basic current-sample analysis still works, but a requested history bound is inconclusive. An unused feedback variable does not block the analysis.

At each node the oldest possible read uses the maximum local lookback. The sender selection is monotone, so moving to an earlier read can only leave the upstream index unchanged or move it back. The calculation bounds syntactic dependencies under uninterrupted successful operation. Branch correlations, algebraic cancellation and initialization can make the bound conservative. It does not bound how long a mode, guard, reset, fault or independent supervisory decision can influence later behavior.

`fresh` checks the current chain of reads at admission and again through the age supplied to the kernel. `history` is a static admission condition. It does not add a per-value timestamp to target state. A real host must monitor synchronization, arrivals, continuity, generation and valid history. If those assumptions can fail, invalidate the affected state and enforce a recovery policy independently.

## Counting every phase pair

The [technical note](../output/pdf/clockwing-routes.pdf) derives a shortcut for the three rates and timing constants of this example. The filter and fan phases, in that order, can be written as

```text
(40 + a + 250m, 40 + a + b + 500d)
124 ≤ a ≤ 196         134 ≤ b ≤ 253
0 ≤ m ≤ 2             0 ≤ d ≤ 1
a + b ≤ 388           a + b + 1552 ≤ L
```

Here `L` is the fan history limit. All variables are integers. The maximum current age is `a + b + 552` µs and the maximum history age is `a + b + 1552` µs. The same fan job attains both bounds. For each of the 73 values of `a`, count the remaining `b` values and multiply by six. This gives 41,214 pairs for `L = 1940` and 5,166 for `L = 1850`. At [exactly 1,810 µs](https://ox24.github.io/clockwing/route.html?filter=164&fan=298&history=1810) six pairs fit. One microsecond less admits none.

Run `lean proofs/Cooling.lean` to check this derivation independently of the sweep. The theorem `counted` constructs a duplicate-free list of precisely the pairs satisfying the two links’ constraints at **all integer releases**, for any integer history limit. It proves that the list length equals the formula. The theorem `exact_results` specializes the proof to both budgets. The argument is specific to these periods, envelopes and expression history. Use the general route checker for changed programs or parameters.

## Fault and recovery experiment

The replay takes one signed sensor value per source release. Add `lost Probe` after a value to drop its packet. The host puts the sensor at its earliest release, the other clocks and reads at their latest positions, and uses the full work and transmission budgets. All three controllers execute their actual program. The [browser replay](https://ox24.github.io/clockwing/route.html#loss) uses the three direct Wasm files. The [native replay](../src/route/replay.rs) uses the Rust kernel. Neither contacts a device.

When sample 12 disappears, filter job 8 sees 11 and returns `Sequence`. Fan job 6 receives an invalid frame and requests its demonstration fallback. With delivery intact the fan also requests “on”. The next command differs because the filter reset to 20 °C. With delivery the next average is 74.9 °C. After loss it is 49.9 °C. The replay shows why fault metadata and state matter even if a single output byte looks correct.

## Evidence and bounds on the checker

[Lean checks the generation and age argument](../proofs/Route.lean) over integer releases for every route prefix. A [separate word decoder](../proofs/History.lean) checks syntactic input reachability and the inferred lookback. The history proof bounds paths satisfying the emitted delay relation. The correspondence of this relation to an installation, target execution, wiring and actual signal meaning still requires review. The [Wasm validator](../validation/README.md) checks each module separately.

`--sweep` exhausts all integer phase pairs for the last two nodes of a three-node route. The source stays fixed. Each row gives the middle phase, an inclusive last-node start, an exclusive end and the first violated condition or `admitted`. Each of the two model variants has 750,000 pairs. Of these, 41,214 meet the reference limits and 5,166 meet the tighter history limit. The [experiment](../research/routes.py) uses a separate calendar of early and late deliveries. The [archive](../research/results/route.json) reports counts, age histograms and hashes.

The regular analysis limits the sum of prefix job counts weighted by link count to one million. A visit can trace the current and historical paths. The proof generator caps this weighted count at 4,096. Sweeps allow one million pairs and 20 million link visits including both paths. The simulator accepts at most 100,000 jobs across the route. Limits and proof failures give no positive result.

## Retained samples and communication

The [three-node trend project](../projects/trend) connects ordinary functions. The middle function declares `history 1`. This limits the number of earlier calls affecting its successful return. A receiving node in a `.route` file can specify `history 1978`. This limits the age at output handoff to 1,978 µs, measured from the sampling instant of the oldest contributing generation. The route checker derives dependencies separately from the program operations. The two bounds have different units and proof obligations.

Use `--lineage TRACE` for the usual replay CSV with read and handoff times, generation endpoints and their ages. The [column definitions](history.md#what-the-csv-records) describe the conservative treatment of branches and reset. Use `--check Route.lean` to compare a supplied certificate and check the regenerated theorem. In a release kit the reference file for this example is `projects/trend/generated/Route.lean`.

## Delay history across rates

The [Warm route](../timed/warm.route) uses a 500 µs temperature producer and a 1,000 µs sampled timer. Run `clockwing route timed/warm.route --verify` and `clockwing route timed/warm.route --replay timed/warm-source.trace`. An input may be 256 µs old on the current publication. The 2,000 µs delay can also depend on readings up to three local periods earlier, giving a 3,256 µs bound. Changing the history budget to 3,255 rejects the route.

A timer counter has feedback, but its output depends on a finite window. The [weighted check](../proofs/Weighted.inc) uses [a suffix theorem](../proofs/Timer.lean) for the timer result. It checks each matched instruction slice. An ordinary state read contributes one scan and each delay adds its cap to the lags of its input dependencies. Sum along paths and take the largest lag at a join. An unrestricted cycle through an ordinary cell still gives an inconclusive history. The [clock guide](clock.md) explains the distinction between decision influence, stored state and the latest packet's age.
