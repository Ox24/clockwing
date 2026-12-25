# Periodic jobs and sporadic events on one processor

Use [the interactive project](https://ox24.github.io/clockwing/mixed.html) or a native Clockwing kit. This model checks one work-conserving FIFO processor with no preemption between jobs. It covers arbitrarily long sequences of releases. It assumes the processor, dispatch and arrival contracts hold. The example prices are hypothetical.

The distinction that matters for hard real time is between an upper bound and a counterexample. An adequate upper bound proves every legal execution is timely in the model. A loose upper bound can fail to establish that guarantee. An explicit late execution rules it out.

## Give the workload a release policy

Write functions normally. Use the same functions in a library or in other deployments. A deployment selects an entry in each source file. The examples below show the actual entry lines. Each link opens the complete program.

| Job | Entry | Release policy |
|---|---|---|
| 0 | [Subtract a buffer mean](../programs/center.cw) | `every 1ms` from offset 0 |
| 1 | [Compute extrema and mean](../programs/frames.cw) | `every 1ms` from offset 200 µs |
| 2 | [Recognize a sequence gap](../programs/stream.cw) | `sporadic 750us` with no fixed phase |

```clockwing
entry center[4] every 1ms deadline 200us fallback [0; 4];
entry summarize every 1ms deadline 200us fallback Stats { low: 0, high: 0, mean: 0 };
entry receive sporadic 750us deadline 210us fallback Status.Waiting;
```

These are three separate files. The [manifest](../events/mixed.cws) supplies their order, host profiles, memory and common processor contract. A mixed deployment requires at least one entry of each release class. It rejects isolated calls. The processor model accepts at most eight jobs. One guest page has 65,536 bytes.

```text
mixed 3000
# Two periodic functions and one event handler. Target times are nanoseconds.
supply 5000 loss 1000
opcode 4 entry 6000 exit 1500
memory 196608
run ../programs/center.cw events.host
run ../programs/frames.cw offset.host
run ../programs/stream.cw sporadic.host
```

The first line means that the host can take up to 3,000 ns to dispatch each job, even when the queue has been idle. Each 5,000 ns interval supplies at least 4,000 ns to the running job. An operation costs at most 4 ns of processor service. Entry and exit add at most 6,000 and 1,500 ns. The profiles are expressed in microseconds. The manifest and replay use nanoseconds.

## Reproduce an admission proof

Run from the root of a kit. On Windows substitute `.\clockwing.exe` for `./clockwing`. The compiler can show a schedule, simulate releases and export proof inputs without Lean or Z3.

```sh
./clockwing mixed events/mixed.cws
./clockwing mixed events/mixed.cws --simulate events/mixed.txt
./clockwing mixed events/mixed.cws --emit checked-mixed
./clockwing mixed events/mixed.cws --check checked-mixed
python tools/review_system.py --mixed events/mixed.cws checked-mixed
```

Choose a new directory for `--emit`. Use `--verify` in place of `--check checked-mixed` to verify directly without an export. Both verification modes check the source obligations and regenerated proof. They need Lean 4.19.0 and Z3 4.15.3. The last command requires Python 3.11 or later and Lean with Lake. It checks the original files and exact guests using a separate reader. It ignores the schedule and any proof script in the submitted directory.

| Job | Elapsed service | Latest start after release | Response bound | Relative deadline |
|---|---:|---:|---:|---:|
| `center[4]` | 24,672 | 29,012 | 53,684 | 200,000 |
| `summarize` | 23,744 | 29,012 | 52,756 | 200,000 |
| `receive` | 23,012 | 57,416 | 80,428 | 210,000 |

All values in this table are nanoseconds. Arrival starts the clock. Handoff ends it, including on a fault. These are upper bounds. The measured duration of a development run is irrelevant to the proof.

## What the proof assumes

1. A periodic job arrives at every time `phase + k × period` for integers `k ≥ 0` on one local clock. A sporadic source can arrive at any time subject to its minimum gap. Releases keep coming independently of queue state. There is no coalescing, dropping or catch-up rule.
2. The processor handles releases in nondecreasing time order. Ties can have any order. Handoff at time `t` frees the position before another arrival at `t`. Dispatch begins as soon as both the job has arrived and the previous job has handed off. Dispatch cost is an elapsed-time bound, including any scheduling delay.
3. The [processor contract](systems.md) bounds preparation, publication and joint demand, including unavailable service. Each source and host must pass its local checks. The host timestamps and supplied byte transfers must satisfy the [delivery model](verification.md).
4. The proof covers queue waiting, dispatch, successful and fault returns, and the number of pending jobs, including one running job. The memory check counts separate guest linear memories. It does not allocate a real queue or certify a runtime, host stack, bus, actuator, physical clock or operating system. Provision and justify those components separately.

The replay format is one row per release in FIFO order. Rows contain `release_ns job` or `release_ns job dispatch_ns service_ns`. Omitting the last two fields selects both upper bounds. Replay refuses off-grid releases, skipped periods, unfinished ties at the last timestamp, early events, out-of-range durations and timestamp overflow. A new replay starts with an empty queue. A rejected row leaves the incremental queue unchanged. Starting a new replay is not a hardware reset or a claim that outstanding work can be discarded safely.

## Why the per-job bound holds

Let `S` be dispatch time, `Cᵢ` the elapsed service bound and `Jᵢ` the latest allowed start relative to release. For each earlier periodic stream `j` and arriving periodic stream `i`, compute the smallest possible nonnegative separation using the greatest common divisor of the two periods. Use zero separation if either stream is sporadic.

```text
g        = gcd(periodᵢ, periodⱼ)
lagⱼᵢ   = (phaseᵢ − phaseⱼ) mod g
chargeⱼᵢ = min(S + Cⱼ, max(0, Jⱼ + Cⱼ − lagⱼᵢ))      for j ≠ i
Rᵢ       = S + Cᵢ + sum of chargeⱼᵢ over all j ≠ i
```

Require `Rᵢ ≤ deadlineᵢ`, `Rᵢ ≤ gapᵢ` and `Rᵢ − Cᵢ ≤ Jᵢ` for every job. Equality is allowed. The gap for a periodic stream is its period.

The proof is by induction over release order. Earlier jobs have already been shown to finish within their start and service windows. There can be at most one unfinished job per stream because each response fits within its own minimum gap. For any unfinished earlier job, two bounds hold. Adding it to the queue costs at most one dispatch plus its service. Its finish is also bounded by its release plus its entire start and service window. The release separation tells how much of that window can remain. Taking the smaller charge and summing over distinct pending jobs bounds outstanding work. Adding the new job in full closes the induction. An arbitrary tie order and a shorter service cannot invalidate the conclusion.

[Mixed.lean](../proofs/Mixed.lean) proves separation, the outstanding work bound, queue capacity and completion. The safety result also covers prefixes with missing releases. The `periodic` theorem uses an explicit completeness premise to cover every due period. The [deployment theorem](../proofs/Clockwing/Mixed.lean) connects this reasoning to the source files, exact WebAssembly bytes, profiles and the two stages of actual service. The [independent review](../research/results/mixed-review.json) records the verified files.

## Three different outcomes

- **Admitted.** At the default 200 µs offset, neither periodic job can still be active when the other arrives. At [55 µs](https://ox24.github.io/clockwing/mixed.html?case=partial), the first job may still contribute up to 4,672 ns. The second response bound rises from 52,756 to 57,428 ns.
- **Unresolved.** At [53 µs](https://ox24.github.io/clockwing/mixed.html?case=unknown), the second start bound exceeds its 35,000 ns allowance by 684 ns. The compiler refuses admission. Its sum may combine delays that cannot occur together. This calculation alone cannot establish a late execution.
- **Refuted.** In [the two-job example](https://ox24.github.io/clockwing/mixed.html?case=miss), both individual checks pass. The event precedes the periodic job at time zero. With the permitted 100,001 ns dispatch on each release, the second job starts at or after 200,002 ns. Its deadline is 200,000 ns. Any nonnegative guest execution time leaves the second job late.

## Verify the counterexample

The first two commands below pass. The third refuses the shared deployment. Run them separately.

```sh
./clockwing check programs/center.cw events/slow.host
./clockwing check programs/stream.cw events/slow.host
./clockwing mixed events/overload.cws
```

Use the [release order](../events/tie.txt) to check a negative claim.

```sh
./clockwing mixed events/overload.cws --witness events/tie.txt --emit checked-miss
./clockwing mixed events/overload.cws --witness events/tie.txt --check checked-miss
python tools/review_system.py --mixed events/overload.cws checked-miss --witness events/tie.txt
```

With `--witness`, success means **a missed deadline was demonstrated**. The report is `miss.txt` and the proof is `Miss.lean`. The positive deployment uses `schedule.txt` and `System.lean`. The [refutation proof](../proofs/Clockwing/Miss.lean) checks that the original trace supplies a complete legal prefix and that service cannot improve the earliest possible handoff for that dispatch choice. The [independent review](../research/results/miss-review.json) also binds the trace bytes.

A witness accepts only `release_ns job` rows, up to 128 releases and 16,384 bytes. Reversing the tie or reducing dispatch to 100,000 ns removes this particular lower-bound argument. Either change could still leave a late workload. No safety guarantee follows from an unsuccessful search for a miss.

## Repeat the experiment

Run `node research/mixed.mjs --kit --check` in a native kit. The [calendar simulator](../research/mixed.mjs) enumerates a full millisecond of periodic offsets at 1 µs resolution. It builds an explicit calendar and counts processor service ticks independently. It compares responses, starts, queue occupancy and handoff times with the browser compiler. The native compiler checks a subset of traces and both packaged examples.

The [record](../research/results/mixed.json) contains 894 admissions and 106 refusals across 1,000 offsets. The simulator compared 67,404 releases across 7,169 traces, including 3,576 ties. Its sparse trace crosses the exact integer limit of double precision. The theoretical queue bound is three. The largest observed occupancy in this finite experiment was two. These experiments challenge the implementation. The general guarantee comes from the proof under the stated assumptions.
