# Delays, edge detection and response budgets

[Run the experiment](https://ox24.github.io/clockwing/timer.html) · [Edit Settle](https://ox24.github.io/clockwing/lab.html?task=settle) · [Read the technical note](../output/pdf/clockwing-timer.pdf) · [Inspect the Lean rules](../proofs/Timer.lean)

A task with a 1 ms period sees a sensor high on three consecutive scans. If the first reading occurs at 10 µs and the third at 2,000 µs, the high observations span only 1,990 µs. A counter that assumes exactly two milliseconds have passed can switch early.

```text
task Settle period 1000 deadline 180 fresh 150
clock jitter 10
input present : bool at 0
output qualified : bool at 0 fallback false
output entered : bool at 1 fallback false
output left : bool at 2 fallback false

delay stable = present for 2000 within 3115
rise began = stable
fall ended = stable
write qualified = stable
write entered = began
write left = ended
```

The [complete example](../timed/settle.cw) also checks three postconditions. With a CLI kit in this directory, the following commands work without a real-time kernel.

```sh
./clockwing check timed/settle.cw profiles/local.host
./clockwing run timed/settle.cw profiles/local.host timed/settle.trace
./clockwing prove timed/settle.cw
./clockwing verify timed/settle.cw profiles/local.host
```

On Windows use `.\clockwing.exe`. In a source checkout replace `./clockwing` with `cargo run --`. Only the last command needs Lean and Z3.

## Reading the declarations

| Form | Meaning on a successful scan | Extra slots | Private cells |
|---|---|---:|---:|
| `clock jitter J` | Read the local observation offset once. Require consecutive local job IDs. | 1 | 2 shared |
| `delay y = x for d` | True if the current run of sampled highs spans at least d µs. | 20 | 2 |
| `within W` after a delay | Statically require the first qualifying scan to hand off within W µs of the first high observation. | 0 | 0 |
| `rise y = x` | True for the first high after a low. | 4 | 1 |
| `fall y = x` | True for the first low after a high. | 4 | 1 |

The slot counts exclude the expression for `x`. Each expression is Boolean and evaluated once per scan. Each new name denotes the current Boolean result. The input of an edge block starts false. After a reset, a high on the first scan therefore produces a rising edge. No falling edge is synthesized on a rejected scan. The complete declared fallback image takes priority.

Put `clock jitter J` immediately after the header, before ports or expressions. Use a whole number of microseconds with `0 ≤ J < deadline`. A zero value still enables continuity checks. The host profile's jitter bound must be no larger than J. Use positive integers for d and W. A delay may exceed the period. Put preconditions before timed blocks. Each occurrence has its own private state. There is no timer thread or wall-clock call inside the controller.

A delay measures the time between **local observations**. It cannot see a low pulse between readings. A receiver may legitimately see the same producer value more than once. Its elapsed time measures how long the received condition has held at consecutive local snapshots. It does not characterize the uninterrupted state of a remote process. A cascaded delay starts when its own input first qualifies. A `within` check applies even if the program never writes the result to an output. Assert the desired output relation separately.

## Host contract and faults

For release k with nominal time `t₀ + kP`, supply the observed offset `uₖ` in `Stamp.start`. The snapshot time is `t₀ + kP + uₖ` on one local time base. Report the elapsed time since the same nominal release to `finish`, measured immediately before the final guard. Age is the oldest input age at the snapshot. Include timestamp error, clock drift, quantization and any input capture skew when relating this integer model to physical time.

The first accepted job may have any unsigned 32-bit ID. After that, the locally expected job must be the exact successor of the last accepted job. The source of that ID must be independent of the received frame. If a supervisor relabels missed jobs consecutively, the kernel cannot recover the actual elapsed time. Start a deliberate new session before exhausting the counter. A transition from 4,294,967,295 to zero fails even if the received and expected labels match.

1. Invalid metadata takes priority. A mismatched sequence or a discontinuity gives `Sequence`. In a bound task an offset above the admitted jitter j gives `Clock` before any signal is read. An offset above J always fails.
2. The normal scan checks ranges, preconditions, arithmetic, assertions and postconditions. Every successful update is staged.
3. The final gate checks elapsed time against the snapshot, the deadline including the reserved tail, the admitted work budget and input freshness. Both a missed deadline and an overrun of the work budget give `Late`. Any fault discards staged changes, resets ordinary state and timer memory, forgets the previous job and publishes the declared fallback to the host.

A false level clears only its delay. A rejected scan resets the whole task. A stopped processor cannot invoke `finish`. See the [independent output guard](guard.md). With a snapshot pinned at nominal release, use its true offset of zero. Charge all subsequent waiting to the time from the snapshot to handoff. The ordinary example charges jitter **before** the snapshot, so a change of sampling convention needs a matching cost profile. Never use an unrelated CPU wake time as the sample timestamp.

## Bounded memory and exact decisions

Let n count previous consecutive highs, a be the first observed offset and u the current offset. On the first high substitute `a = u` so the span is zero. A later high qualifies when

```text
nP + u − a ≥ d
```

The compiler uses `q = ceil((d + J) / P)`. On high, save `min(q, n+1)` and a. On low, clear both. At q the shortest possible span is `qP − J ≥ d`. Replacing a larger count by q therefore preserves the decision forever while the input stays high. A smaller cap in this representation fails for a run starting at J with a current offset of zero. This statement concerns this counter and comparison. It is not a lower bound on the number of bits for every possible implementation.

The compiler computes q in wide arithmetic and requires `q+1` and `qP+J` to fit in signed 32 bits. The offset is available only through the timed operators. Ordinary state and private block cells share 14 positions. Cells 14 and 15 hold a continuity flag and the last job's raw bits. The machine retains its 1,280-byte workspace. That count excludes the host, stack, read-only program and external buffers.

## The latest qualifying handoff

Write j for the **host** jitter limit, with `0 ≤ j ≤ J`. Let C bound the work from snapshot to handoff, including the reserved tail. For a sustained run of accepted highs define

```text
r = ceil((d + j) / P)
a* = max(0, (r−1)P + 1 − d)
L = rP + j − a* + C
```

Number the first observation zero. Release r must qualify because even its earliest read is late enough. If the first qualifying release is r, its predecessor failed, hence `(r−1)P < d+a`. With integer timestamps this requires `a ≥ a*`. An earlier qualifying release cannot be worse because `a* ≤ j < P`. The schedule with first offset a*, all intervening offsets zero, final offset j and work C attains L in the independent bound model.

For Settle, `r = 3` and `a* = 1`. A first read at 1, the next two at 1,000 and 2,000 and the last at 3,010 give 3,009 µs between observations. Add `C = 10 + 2 × 43 + 10 = 106`. This explains the [3,115 µs witness](https://ox24.github.io/clockwing/timer.html?first=1&third=0&fourth=10). A [3,114 µs budget](https://ox24.github.io/clockwing/lab.html?task=settle&budget=3114) leaves room for 42 instructions. The task has 43. The scan deadline and current-input freshness alone would allow 65.

Admission checks each `within` clause alongside the scan and link budgets. A bound controller enforces the two premises shared by the delays. The snapshot offset must fit j, and `elapsed + commit − start` must fit C. With start 5 and commit 10 the last permitted finish reading is 101. At 102 the example rejects the result, even though the deadline is 180. See jobs 17 and 18 in the [trace](../timed/settle.trace).

The CLI, generated Rust and both Wasm targets carry the profile. In a Rust application use `Program::bind(&profile)`. The low-level `Program::task(commit)` constructor is the unprofiled model for functional tests. It checks the source clock J and has no profile price. The monitor observes only the times the host supplies. Honest timestamps and a final transfer within the reserved tail are still assumptions. A successful trace alone cannot establish the platform cost bound. The witness is for the timing envelope and need not be reachable for every controller, input history or physical clock.

### Inverting the budget

For fixed P, j and C, the compiler reports the maximum delay permitted by W in the timing model. Put `B = max(0, W−C−j)`. Then

```text
d_max = max(0, B − min(P−1, (B mod P) + j))
```

For a fixed first offset a, the unavoidable qualifying job is `ceil((d+a)/P)`. Its latest handoff fits precisely when `d+a ≤ P floor((B+a)/P)`. The largest remainder of B+a over offsets 0 through j is `min(P−1, (B mod P)+j)`. Subtracting it gives the displayed ceiling. The [Lean proof](../proofs/Timer.lean) checks both directions, including W too small for any positive delay. Other typing, range, history or controller requirements can rule out a timing-feasible value. A smaller requested hold time changes the application semantics. Clockwing never makes that change automatically.

## Distributed example

```sh
./clockwing route timed/warm.route --verify
./clockwing route timed/warm.route --replay timed/warm-source.trace
```

[Probe](../networks/sensor.cw) samples every 500 µs. [Warm](../timed/warm.cw) consumes the selected reading every 1,000 µs. The [route](../timed/warm.route) uses a 20–80 µs link, two clock error budgets of 3 µs and phases 40 and 200. Its bound is 256 µs for the newest input and 3,256 µs for earlier readings that could influence the decision. Receiver jobs 0, 1 and 2 consume producer jobs 0, 2 and 4. At receiver job 7, producer job 14 is missing. Job 13 fails the selection check. The timer restarts at receiver job 8 and qualifies again at 10.

The replay checks the upstream job before mapping a successful frame to the receiver's local job ID. The local [trace](../timed/warm.trace) starts at that mapping boundary. For multi-rate hosts, keep the remote and local tickets separate. Apply the current-input age limit to the chosen upstream origin. The local response bound uses the receiver's time base. A physical interval with endpoint uncertainty needs additional error margins.

For the delay, q prior observations plus the current one suffice to decide the result. If a prior observation was false or a fault, its reset erased the prefix. Otherwise both histories contain at least q highs, and the next high necessarily qualifies. The first offset may still be stored. The bound concerns **influence on the decision**, not the physical residence time of stored bytes.

The [weighted graph](../src/lookback.rs) extends this window across expressions, edges and old cells. It sums successive lags and takes the maximum along alternatives. The [Lean checker](../proofs/Weighted.inc) checks each delay template and a bound for every relevant writer against the emitted listing. Any unrestricted state cycle on a path to the output still prevents a finite certificate. History bounds describe data dependence on successful scans. They exclude effects on timing, refusal and availability.

## What was checked

- [Timer rules](../proofs/Timer.lean) prove decision equality over finite traces, a smaller-cap witness, the response bound, its attainment, and forgetting the earlier prefix. [Block expressions](../proofs/Blocks.inc) and generated `BlocksInstance.transfer` theorems evaluate concrete instruction slices against these decision and update functions.
- `prove` checks every feasible offset 0 through J along with every input tuple. The explorer identifies states differing only in the previous generation. Every conforming next step can be renamed to a new first ID. Missing jobs and exhaustion are fault paths tested separately. The explorer assumes zero snapshot age and zero work to isolate functional behavior. For Settle this gives 44 application states and 968 transitions.
- [The independent experiment](../research/timers.py) checks 77,407 scans. Of 14,641 four-offset combinations, 7,986 qualify on the third observation and 6,655 on the fourth. Eleven reach the peak. These are counts on an integer grid. They are not probabilities for a device.
- The [direct Wasm validator](../validation/README.md) includes the hidden continuity state and a 33-bit successor test. It checks actual guest bytecode using a separate implementation of the CWV1 relation. A passing result is conditional on the reference, validation code and solver. No proof covers the complete language implementation or a physical deployment.

## Related designs

[CODESYS TON](https://content.helpme-codesys.com/en/libs/Standard/3.5.15.0/Timer/TON.html) and Beckhoff's [rising](https://infosys.beckhoff.com/content/1033/tcplclib_tc2_standard/74391563.html) and [falling](https://infosys.beckhoff.com/content/1033/tcplclib_tc2_standard/74390027.html) blocks motivate the operator vocabulary. Clockwing defines its own sampled semantics and initial state. No IEC conformance is claimed. [Hu, Lawford and Wassyng](https://www.cas.mcmaster.ca/~lawford/papers/fmics08.pdf) study timing tolerances and implementability. [Pang and colleagues](https://arxiv.org/abs/1506.03557) verify real-time function blocks in PVS. [Fernández Adiego and colleagues](https://doi.org/10.3182/20140824-6-ZA-1003.01279) examine PLC timing abstractions and model checking. The experiment here specializes to a periodic task with integer snapshot offsets and an explicit budget for the handoff.

## When the driver supplies nanoseconds

The [device adapter](domain.md#nanosecond-timer-checks) retains the original timestamp of the first high observation. Rounding absolute read offsets upward to the next microsecond can make a sampled duration appear as much as 999 ns longer. The adapter checks both the qualification and its latest local handoff on the original nanosecond clock. [Reading.lean](../proofs/Reading.lean) gives sharp examples. The [recorded timer failures](../devices/ticks.csv) and [C experiment](../hosts/ticks.c) test the two edges.
