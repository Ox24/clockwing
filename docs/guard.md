# What happens if a task stops?

A controller that fails to run cannot execute a fallback. A separate component must have the last word over the outputs. Clockwing generates a **clocked output guard** specialized to the task, complete fallback image, host profile and port layout. This is an offline research model with a Verilog implementation. There is no physical controller or device interface in this experiment.

[Try the stall experiment](https://ox24.github.io/clockwing/studies.html#guard) · [Edit the event trace](https://ox24.github.io/clockwing/lab.html?task=diverter&file=guard) · [Read the technical note](../output/pdf/clockwing-guard.pdf)

## A one-tick difference

Run these commands from a checkout. In a CLI kit replace `cargo run -q --` with `./clockwing` or `.\clockwing.exe`.

```sh
cargo run -q -- guard examples/diverter.cw profiles/pac.host
cargo run -q -- guard examples/diverter.cw profiles/pac.host --replay traces/diverter.guard
cargo run -q -- guard examples/diverter.cw profiles/pac.host --verify
cargo run -q -- guard examples/diverter.cw profiles/pac.host --rtl > guard.v
cargo run -q -- guard examples/diverter.cw profiles/pac.host --lean > Guard.lean
```

Use UTF-8 redirection, for example Bash or PowerShell 7. The first two commands only need the CLI. The third invokes Lean and Z3 on the **controller and guard contract**. The [circuit checks](../validation/README.md#checking-the-output-guard) separately read the generated Verilog. A browser can download the same files from the workbench.

In [the trace](../traces/diverter.guard), a valid result for job 1 arrives at time 1,244 µs, exactly 64 ticks after nominal release. The guard keeps the previous command visible until 1,254 µs. It then opens the diverter. The next snapshot is valid, but the controller sends nothing. At 2,254 µs the guard sets `divert=0` and `inhibit=1` and reports `Missing`. Move 1,244 to 1,245. Now the late submission itself trips `Window` and the diverter never opens.

| Absolute time (µs) | Offset | Event | Visible command after the edge |
|---:|---:|---|---|
| 180 | 0 | New supervised session and first snapshot | Inhibit |
| 228 | 48 | First good scan submitted | Inhibit |
| 254 | 74 | First normal publication | Inhibit |
| 1,180 | 0 | Next snapshot | Inhibit |
| 1,244 | 64 | Second result submitted | Inhibit |
| 1,254 | 74 | Second normal publication | Open |
| 2,180 | 0 | Next snapshot, sender silent | Open |
| 2,254 | 74 | Missing result | Inhibit, disarmed |

A normal publication may have exactly the fallback bytes. Read the cause and publication flag to distinguish them.

## Timing contract

The guard has its own synchronous input boundary and advances by one model microsecond per rising edge. All counters are unsigned 32-bit integers. Let `P` be the period, `D` the deadline, `F` the freshness limit and `N` the instruction count. The profile supplies `J` for jitter, `B` for fixed work, `K` per instruction and `H` for the reserved handoff. Define

```text
last accepted offset L = J + B + N K
publication offset   R = L + H
```

Admission requires the usual [timing checks](verification.md#timing-assumptions) and `0 < L < R ≤ min(D,F)` with `R < P`. For a guarded deployment the host must budget the **complete offer through the receiving edge** in the first interval. Include any checks, serialization, arbitration and clock-domain crossing that occur before receipt. A sender that consumes the entire ordinary response allowance before submitting can be too late. The reserved interval `H` follows acceptance. The model ends at the visible register. If a requirement refers to a bus latch or actuator, budget and verify that path as well.

At each release, a trusted sampler supplies an age upper bound `A` for the oldest current input. The sampler must pin the corresponding coherent image for this job. The gate requires `A ≤ F − R` using subtraction on already checked constants. Thus `A + R ≤ F`, even when adding two raw 32-bit fields could overflow. A local task that ordinarily samples when it starts may need a stricter allowance here because a guarded job takes its snapshot at the nominal release. The sampler must establish generation, session, clock error, validity and age independently of the sender.

For the diverter `L=64`, `R=74`, `P=1000` and `F=420`. An input may be at most 346 µs old on release. The example uses 235 µs. If software starts five ticks later, the same sample is then 240 µs old. The guard still measures from release.

### After the final offer

Suppose a valid offer arrives at offset `a` with `1 ≤ a ≤ L`. No more offers arrive, both releases have healthy snapshots, the session has room for another job and there is no reset, health fault or rearm. The saved result publishes at `R` even if the task has already stopped. The missing result trips the guard at `P+R`. Therefore

```text
gap from final offer to fallback = P + R − a
all possible gaps                = [P + H, P + R − 1]
duration of the last command      = P ticks
```

Every integer gap in this interval is possible **at this interface**. It says nothing about how early the particular CPU can finish. For the diverter the gap ranges from 1,010 to 1,073 µs. If the task finishes at tick 48 or later, the largest possible gap falls to 1,026 µs. The actual moment a processor stops need not coincide with a submission.

Freshness is checked **at publication**. At the final held edge the current snapshot can be `F+P−1` ticks old. The 235 µs example reaches 1,308 µs, and an input at the maximum release age reaches 1,419 µs. Earlier readings carried in state need [a separate history bound](routes.md). A design that needs a shorter hold requires a different output policy or a shorter period.

These statements apply to two valid releases. A failed health signal or absent snapshot can force an earlier fallback. The [Lean development](../proofs/Guard.lean) checks classification of finite event sequences, the periodic counter, publication, silence, exact gap interval and the last-tick age inequality. [Recorded trials](../research/results/guard-intervals.csv) exercise every accepted offset of the eight examples.

### Testing requirements

[Try two limits](https://ox24.github.io/clockwing/lab.html?task=diverter&limits=check) or ask the CLI whether **every** timing in that two-release model fits a pair of caps. Give the maximum delay from the final accepted offer first, then the maximum current snapshot age at any held tick. The first command passes exactly at both endpoints. The second exits with status 1 and prints two witnesses.

```sh
cargo run -q -- guard examples/diverter.cw profiles/pac.host --limits 1073 1419
cargo run -q -- guard examples/diverter.cw profiles/pac.host --limits 1000 420
```

This is a static test of two additional requirements. It does not shorten the hold, change the circuit, or cause a runtime timeout. `GuardInstance.policy` in the generated Lean certificate checks the equivalence for arbitrary nonnegative caps. It uses the full acceptance window, even if a particular controller always needs more than one tick to compute its result.

If the earliest submission is `e` and a sampler independently establishes `A ≤ M`, the exact rectangular bounds become `P+R−e` and `P+R+M−1`. In the demonstration `e=48` and `M=235`. The tighter requirements above would force `P ≤ 974` and `P ≤ 112` respectively. With `D=180` and `D ≤ P` no period can meet both. The Lean theorems `period_budget` and `diverter_period` check this argument. Changing the communication schedule or expiring a command early would require a new analysis.

## Interface and ownership

```text
supervisor ─── reset, health, arm, session ───┐
sampler ────── valid, age at release ─────────┤
                                              ▼
bounded task ── tagged result ───────────► output guard ───► visible register
                       independent clock ────▲   │
                                                 └───────► cause, release and publication
```

Use one writer for the complete assumed 128-byte output image. Byte zero occupies bits 7 down to 0. Signed values are two's complement little endian. Booleans occupy one byte and must be 0 or 1. Unassigned bytes must be zero. A packed fieldbus image needs a separate reviewed mapping and must preserve every unrelated bit. The task has no independent way to energize an output in this model.

| Signal | Meaning at the rising edge |
|---|---|
| `clk`, `reset` | Active-high synchronous reset selects the entire fallback, clears session and job, and sets the next tick to `(P−phase) mod P`. The first edge after reset is time 0 |
| `health` | A trusted input checked every tick, including the waiting and hold intervals. Low trips the guard |
| `arm`, `arm_session` | An external supervisor may arm a disarmed guard only at release with a session strictly larger than the last successful one. No simultaneous offer is allowed |
| `sample_valid`, `sample_age` | Independent snapshot qualification and conservative age at release, required when arming and on every active release |
| `offer_valid`, `offer_session`, `offer_job` | One synchronous offer with an exact copy of the active ticket. Job 0 follows a successful arm |
| `offer_status`, `offer_data` | Zero for an accepted scan, plus the complete candidate. The guard rejects a nonzero status, a range violation or nonzero padding |
| `tick`, `session`, `job` | Register state. The tick before the edge classifies the event. Immediately afterwards it names the next edge |
| `released`, `saved`, `published` | Release pulse, candidate pending and normal handoff pulse. Publication clears the pending image |
| `cause`, `visible` | A 4-bit guard diagnostic and the full visible output image |

An active release increments the job even when the previous command happened to equal the fallback. The counter refuses to wrap. A job that trips the guard may already have advanced the controller's internal state. Recovery requires **external intervention**. Reinitialize the task and its process image, invalidate old traffic, check any plant-specific conditions and then start a newer session. Full reset forgets the previous session. Prevent aliasing across a reset with a supervised flush and a persistent epoch outside the circuit. A fresh epoch is also needed after counter exhaustion.

## Diagnostics and replay

| Code | Name | Condition |
|---:|---|---|
| 0 | Ok | Armed and active |
| 1 | Reset | Reset or awaiting initial arm |
| 2 | Health | Independent health fault |
| 3 | Arm | Attempted rearm without meeting the session, release and disarmed conditions |
| 4 | Sample | Missing valid snapshot |
| 5 | Stale | Release age too high |
| 6 | Exhausted | Next job would wrap |
| 7 | Window | Offer outside `1..L`, including offset 0 |
| 8 | Duplicate | Second offer in the same window |
| 9 | Ticket | Session or job mismatch |
| 10 | Rejected | Nonzero controller status |
| 11 | Image | Invalid field or padding |
| 12 | Missing | No candidate at publication |

Reset has highest priority. Then come health, arm validity, the disarmed latch, job exhaustion, sample checks, offer checks and finally a missing result. A new health or invalid-arm event may change the diagnostic while the guard stays disarmed. All faults discard the pending candidate and replace the entire visible image on the current edge.

A trace gives strictly increasing absolute times in `0..999999`. Blank lines and `#` comments are allowed. Each row has one action. Unlisted edges have high health and no action. The trace ends at the last specified edge. Add an `observe` row far enough ahead to test an otherwise silent interval.

```text
time arm session age
time sample age
time submit session job status output1 output2 ...
time trip
time observe
```

Outputs are decimal values in declaration order. Use `sample` only on release edges. The replay logs submitted rows, release and publication pulses and diagnostic changes. The [Rust API](../src/guard.rs) and [circuit vectors](../examples/guard_vectors.rs) also exercise simultaneous signals and malformed padding.

## What remains trusted

A conforming offer can still contain the wrong command. The guard checks transport identity, time, status and encoding. It relies on the task proof, the correct program being loaded, truthful metadata and a trusted bridge. A frozen source that resends data under new tags violates those assumptions. There is no cryptographic authentication, replay protection across full resets, clock monitor, redundant power path, physical synthesis report, or proof that the chosen fallback is safe for a particular plant.

The [circuit validation](../validation/README.md#checking-the-output-guard) uses the Yosys transition relation and an independent Python specification, plus CXXRTL simulation and negative controls. The Lean event model and symbolic circuit checks are separate. No claim is made about analog behavior, timing closure, output drivers or certified machine safety.
