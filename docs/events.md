# Deadlines for sporadic code

An event handler need not run at regular intervals. A minimum gap rules out a second invocation of the **same handler** too soon. Other handlers can still arrive at exactly the same instant.

[streams.cws](../events/streams.cws) combines the [packet router](../programs/packets.cw) and the [sequence checker](../programs/stream.cw). Each owns its state. The first header line charges dispatch for **every** accepted release. Prices, setup, processor service and trace times are in nanoseconds. Clockwing source durations require units. Profile times use microseconds.

```text
fifo 3000
supply 5000 loss 1000
opcode 4 entry 6000 exit 1500
memory 131072
run ../programs/packets.cw events.host
run ../programs/stream.cw events.host
```

## Build and check

From the repository root, use a built CLI on the path. Choose a new directory for the output. Use a project manifest you trust. Its relative paths locate the sources and host assumptions.

```sh
clockwing events events/streams.cws
clockwing events events/streams.cws --simulate events/arrivals.txt
clockwing events events/streams.cws --emit checked-streams
clockwing events events/streams.cws --check checked-streams
python tools/review_system.py --events events/streams.cws checked-streams --example 0=0,0,1,0,0,0,0,0
```

The first command performs admission arithmetic. Replay evaluates a supplied arrival sequence under the elapsed-time model. Neither invokes a proof checker. The third command emits a proof proposal, a plain text schedule and two direct modules. The fourth compares every file against a new build, asks Z3 for feasibility and functional obligations, and checks `Deployment.deadlines` in Lean. Use `--verify` for the same proof without saving a bundle.

The last command checks independently with Lean and the fixed review files. It consumes the manifest, source bytes, host profiles and numbered binaries. It needs no generated proof, schedule, compiler or solver. The extra values give a feasible first call to handler zero. The first value is the start offset, followed by the flattened arguments. The one in the third position gives the packet a nonzero length. A successful check includes `ReviewEvents.deadlines`. Use the review code from a trusted checkout. Never execute proof scripts from an untrusted bundle.

## Admission

Let Cᵢ be an upper bound on the time from the end of dispatch to the handoff of handler i. The processor may be unavailable for at most L ns in **every sliding window** of W ns. For CPU demand d, Clockwing uses

```text
C = d + ceil(d / (W − L)) × L
B = sum over handlers i of (dispatch + Cᵢ)
```

The first equation follows by inverting the minimum processor supply. Demand includes the guest, up to 128 byte accesses in each direction and the host entry and exit charges. Separate checks cover the work before and after the gate. The source deadline, host profile, memory and first-call assumptions still apply.

For every handler i, require B ≤ minimum gap, B ≤ deadline and B − Cᵢ ≤ the allowed start jitter. The last condition pays for dispatch of i and the whole service and dispatch of every other handler. All comparisons admit equality.

| Handler | Gap | Deadline | Elapsed service | Latest start | Margin to deadline |
| --- | ---: | ---: | ---: | ---: | ---: |
| route | 500,000 | 160,000 | 23,012 | 29,132 | 107,856 |
| receive | 750,000 | 210,000 | 23,132 | 29,012 | 157,856 |

All table entries are nanoseconds. Either simultaneous ordering can put its final handoff at the model bound of 52,144 ns when each stage takes its full allowance. The elapsed envelopes are conservative. One shared processor trace need not attain all individual extrema.

**A boundary test.** With dispatch increased from 3,000 to 5,934 ns, the last router can start exactly 35,000 ns after release. Increase the entry price from 6,000 to 6,001 ns. Both jobs remain locally admissible. The combined check rejects the 35,001 ns requirement. This loses the start guarantee. It does not demonstrate a missed completion deadline on a machine.

## What the proof uses

1. Arrivals are in nondecreasing order. Ties can be ordered arbitrarily. Each source respects its minimum gap. A release must include upstream delivery delay if the requirement begins earlier than insertion into this queue.
2. One work-conserving FIFO serves jobs in order without preempting a job for another handler. A job starts after the later of its arrival and the previous handoff, plus a bounded elapsed dispatch cost. Account for all delays in the host, including interrupts, blocking, copies, wake-up and queue maintenance.
3. At a new arrival t, charge every unfinished job its full envelope. A completed job has no remaining charge. Inductively each old job finishes within B of release. The gap condition therefore excludes an outstanding job from the arriving source. The other unfinished jobs have distinct sources by the same invariant.
4. Adding the new job uses at most one place per source, including the running job. The sum of that subset of charges is at most B. Subtract the arriving job's own service to bound its wake-up time. A handoff at t frees its place before a new arrival at t.
5. The [queue theorem](../proofs/Fifo.lean) supplies this wake-up bound to the [exact guest theorem](../proofs/Clockwing/Events.lean). It gives progress and a timely handoff for **every** modeled completion, including faults. Measured elapsed service fits the envelope and extends the history for induction.

The theorem applies to each finite prefix of an unbounded stream. It assumes available input at release, consistent clocks and stamps, bounded processing costs, host behavior and a guest ready for a new invocation. It does not prove that a scheduler, device, timer or queue implementation enforces these conditions. The memory check counts one private 64 KiB linear memory per guest. Reserve queue storage, runtime state, stack, host and engine memory separately. No hard real-time kernel, queue hardware or fieldbus was used to establish the example prices.

## Reproduce the checks

Each non-comment line of [arrivals.txt](../events/arrivals.txt) gives release time and zero-based handler index. Optionally add actual dispatch time and actual elapsed service. Omission selects the full bounds. A decreasing timestamp, early repeat, unknown handler, arithmetic overflow or elapsed time above a bound stops the replay. The model never quietly drops a job.

```sh
python tools/systems.py
node research/events.mjs --check
python tools/test_events_review.py
```

The [study](../research/events.mjs) compares the browser and native tools against separate arithmetic and queue implementations. The [record](../research/results/events.json) covers seven loss allowances, 24 jitter limits and 33 setup prices. All 5,544 choices pass local checks. The shared test accepts 1,778 and declines 3,766. This grid measures sensitivity to the declared assumptions. It is not a probability distribution or a benchmark of processor speed. A separate set of 65,536 replayed arrivals checks both tie orders, elapsed times and capacity. The negative review tests change the timing data and replace one exact guest.

For broader analyses see [Prosa's FIFO response-time development](https://prosa.mpi-sws.org/branches/master/with-proofs/prosa.results.rta.prm.fifo.bounded_nps.html), [Abstract Response-Time Analysis](https://doi.org/10.4230/LIPIcs.ECRTS.2020.22) and [Network Calculus](https://leboudec.github.io/netcal/). Clockwing uses a deliberately restricted single-processor rule with a self-contained Lean proof.
