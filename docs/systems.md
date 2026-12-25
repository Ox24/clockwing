# Hard deadlines for a complete project

[Open three programs in the browser](https://ox24.github.io/clockwing/project.html) · [Read the paper](../output/pdf/clockwing-language.pdf) · [Inspect the Lean statement](../proofs/Clockwing/System.lean)

A hard deadline is a requirement on **every release**. If the nominal release is at time `r`, the host must finish the output handoff by `r + D`. A faulty input can change what the program must publish. It cannot grant an extension. Detecting a late command, discarding it or resetting the program cannot undo the miss.

Clockwing verifies a conditional claim. The program and its WebAssembly bytes are checkable. So are the response calculation, guest memory allowance and reservation layout. The declared processor service, worst-case costs, wake-up bounds and host protocol must hold on the intended platform. All supplied platform numbers are illustrative. No physical target has been qualified.

## Build and review

The [project editor](https://ox24.github.io/clockwing/project.html) uses the same Rust compiler as the CLI. Select a source, host profile or manifest. Choose **Check project** to regenerate all data. The compiler checks the timing arithmetic and explores up to 50,000 transitions per program. For the two-channel timer this reaches the browser limit. Export the ZIP and use Lean for the full check.

From the extracted ZIP with Clockwing 0.8.10, Lean 4.19.0 and Z3 4.15.3 on your path, run

```sh
clockwing system systems/deployment.cws --check generated
```

Alternatively, use only Python, Lake and Lean from a trusted source checkout. Replace the first path in this command.

```sh
python /path/to/clockwing/tools/review_system.py systems/deployment.cws generated
```

The project manifest is a **trusted list of file paths**. Inspect the paths first. Only pass manifests for which you intend to read the listed files. The fixed checker never evaluates submitted proof text. It reads the programs, profiles and numbered binaries, checks a feasible first call for each and derives the complete schedule. Code and package files from an untrusted author are data. Use your own trusted copy of the checker and definitions.

### Using the CLI kit

Extract the [release](https://github.com/Ox24/clockwing/releases/tag/v0.8.10). Run the following in the kit directory. Use `.\clockwing.exe` on Windows. The source checkout uses `cargo run --release --` in place of `./clockwing` and `dist/systems/control` in place of `systems/generated/control` after building.

```sh
./clockwing system systems/control.cws
./clockwing system systems/control.cws --emit review-files
./clockwing system systems/control.cws --check review-files
python tools/review_system.py systems/control.cws review-files
```

| Operation | Meaning |
|---|---|
| No option | Read the files, build the direct guests and evaluate admission. No proof tool runs. |
| `--lean` | Print a standalone proof proposal. |
| `--emit DIR` | Write a **new** directory with `task-0.wasm` and the other numbered guests, `schedule.txt` and `System.lean`. Refuse an existing directory. |
| `--verify` | Require Z3 feasibility and functional checks, then check a freshly generated proof with Lean. |
| `--check DIR` | Compare reports, generated proofs and exact binaries against the project before running the same proof checks. A mismatched proof is rejected. |
| `tools/review_system.py` | Use the independent Lean reader and a fixed statement. Only the numbered guests are needed in the second directory. This route also checks a successful first call. |

A successful compiler-assisted check reports `Deployment.deadlines`. The fixed review reports `ReviewSystem.deadlines`. Both prove `ClockwingSystem.Verified` for the supplied bytes. The fixed reader tries offset zero with in-range input values nearest zero. Supply `--example 1=0,0,1,1` to choose a particular initial snapshot for task 1. The first number after `=` is the offset in µs. The others are input integers in declaration order. An unsuccessful witness, timeout or failed tactic leaves the claim unproved.

## The project file

[control.cws](../systems/control.cws) supplies the following contract. The first two lines use **nanoseconds**. The timing fields inside programs and profiles use **microseconds**.

```text
supply 5000 loss 1000
opcode 4 entry 6000 exit 1500
memory 196608
run ../examples/thermal.cw ../profiles/local.host
run ../blocks/merge.cw arbiter.host
run ../blocks/pair.cw inputs.host
```

- `supply W loss B` requires at least `W − B` units of processor service in **every sliding window** of length W. Require `0 ≤ B < W`. This includes windows across releases. Neither a utilization percentage nor a cap on processor consumption gives this guarantee.
- `opcode p entry E exit Z` gives an upper bound on processor demand. Every counted operation costs at most p ns, where p is positive. E and Z pay for other work before and after the final clock read. Include all host computation, overhead and transfers outside the modeled guest. Do not lose time at a boundary between stages.
- `memory M` is a total in bytes for direct guest linear memories. Each instance needs one 65,536-byte page. A manifest can repeat a program under different host profiles. Budget the stack, engine, code, host buffers and interrupt context separately.
- `run SOURCE.cw PROFILE.host` declares one task in manifest order. Names are relative to the manifest. The program supplies period, deadline and freshness. The host supplies phase, release jitter, execution allowances, memory and any link bounds. The dispatcher must realize these assignments on a common clock.

The three header lines appear in that order. Each active line is one record, with `#` comments and blank lines ignored. Durations and memory are unsigned 32-bit integers. Use one to eight jobs, path labels of at most 255 ASCII bytes each, and a manifest of at most 16,384 bytes. The proof loader reads up to 65,536 bytes per program or direct module and 16,384 per profile. A browser project has a combined 256 KiB editor limit. Its fixed file names can be reused or reordered by editing `run` lines. Use the CLI for arbitrary local file names.

## What the proof checks

### 1. Program and file

The Lean reader parses the exact source and profile. It expands blocks and checks state separation. The [file theorem](origin.md) then connects the mathematical task to a restricted WebAssembly decoder and the exact binary. The guest has an idle state, a staging call and a publishing call. Clockwing checks actual paths through `begin` and `finish`, including error handling. Task code cannot reenter itself or allocate memory during these calls.

### 2. Processor time and elapsed time

For a task with N register instructions, let `C = fixed + N × step + commit` and `H = commit`, both in µs. The first obligation is `J + C ≤ D ≤ T`. The host allowance before the final clock read is `C − H`. Publication has H. For a local sample taken at start, require `C ≤ F` where F is maximum sample age.

Let the guest caps be a for `begin`, z for `finish` and t for the pair. Even if the example uses one input and one output, the deployment charges up to 128 writes and 128 reads. An in-range input write costs 12 modeled operations and a read costs 6. The corresponding bounds on **processor demand**, in ns, are

```text
A = E + p × (1536 + a)
Z' = Z + p × (z + 768)
U = E + Z + p × (1536 + t + 768)
```

A processor may be interrupted. For n elapsed nanoseconds put `q = floor(n/W)` and `u = n mod W`. Under the sliding service contract, the minimum available processor time and the maximum duration to receive d units are

```text
service(n) = q × (W − B) + max(0, u − B)
L(d)       = d + B × ceil(d / (W − B))
```

A full window must supply `W − B`. The incomplete window can lose at most B. Withholding the first B ticks of every W attains the lower bound. The general [supply proof](../proofs/Supply.lean) covers arbitrary admissible service streams. For the proposed total duration, Lean checks both that it suffices and that one tick less cannot guarantee the stated worst-case demand. This is a sharp service bound. It does not show that the chosen CPU price is tight on hardware.

The compiler requires

```text
A  ≤ service(1000 × (C − H))
Z' ≤ service(1000 × H)
R  = 1000 × J + L(U)
R  ≤ 1000 × D ≤ 1000 × T
```

A shorter preparation stage cannot license a longer publication path. The last clock read reserves H. Conversely, the total time uses the joint demand on the **same service stream**. It need not pay for two independent worst-case interruption patterns.

### 3. Every completion

For any idle prefix of guest calls, any permitted transfers and stamp, and any bounded work and service stream, [the dispatch theorem](../proofs/Clockwing/Dispatch.lean) establishes existence of a job and bounds every such completion. The first-stage cost is independent of the future gate reading. This permits charging preparation, determining the actual clock word and then selecting the correct outcome and second-stage cost.

The host records `start = ceil(wake_ns / 1000)` and `elapsed = start + ceil(prepare_ns / 1000)`. Round each duration separately. With a one-nanosecond wake offset and one nanosecond of preparation, rounding the total and subtracting the rounded wake time would lose the entire preparation interval. The host must also bound any physical clock error and account for the work of reading the clock.

Every modeled result reaches handoff by `release + R`, including rejected inputs and fallback. On success, the initial age plus the two elapsed stages stays within F. Healthy permitted inputs with enough freshness must succeed. All of this assumes that each job is invoked on time, receives available service while ready, and runs its stages consecutively without an unaccounted sleep or lock wait.

### 4. All future reservations

Job k of task i owns the half-open interval `[phase + k × period, phase + k × period + R)` including the wake delay. For each task pair, reduce both phases modulo the greatest common divisor g of their periods. In phase order `a, b` require `a + R₁ ≤ b` and `b + R₂ ≤ g + a`, or the reverse order. These residues recur at every release. The [separation theorem](../proofs/Lane.lean) covers all job pairs, including each task against itself. The check never unrolls the hyperperiod.

| Program | Release phase | Period | Wake + worst service | Deadline | Margin |
|---|---:|---:|---:|---:|---:|
| Thermal | 0 µs | 10 ms | 10,000 + 22,252 ns | 200 µs | 167,748 ns |
| Merge | 40 µs | 1 ms | 10,000 + 22,924 ns | 180 µs | 147,076 ns |
| Pair | 80 µs | 1 ms | 10,000 + 23,732 ns | 200 µs | 166,268 ns |

The smallest separation is 7,076 ns. Set `phase 0` in [arbiter.host](../systems/arbiter.host) to see a collision even though each program is individually schedulable. This test assumes one processor and exclusive reservations. It does not schedule preemptive priorities or prove that a particular operating system enforces them.

## The fault that finishes one nanosecond late

[Strict](https://ox24.github.io/clockwing/project.html?project=strict) uses the same fan law with a deadline of 58 µs and a freshness bound of 48 µs. [Late](https://ox24.github.io/clockwing/project.html?project=late) increases exit cost by one nanosecond. The profile, program, binary and supply remain identical.

```sh
./clockwing system systems/strict.cws --check systems/generated/strict
./clockwing system systems/late.cws
```

The second command must exit with a failure. The following is one permitted service pattern with a full input and output transfer, a 10 µs wake delay and 1,000 blocked ns at the start of each 5,000 ns window. The final gate is read at 48 µs. Temperature is zero. The aged frame is a deliberate fault injection outside nominal fresh sampling.

| Exit cost | Age at snapshot | Decision | Fan | Handoff | Deadline |
|---:|---:|---|---:|---:|---|
| 4,720 ns | 0 µs | Ok | 0 | 57,996 ns | 4 ns early |
| 4,720 ns | 1 µs | Stale | 1 | 58,000 ns | At deadline |
| 4,721 ns | 0 µs | Ok | 0 | 57,997 ns | 3 ns early |
| 4,721 ns | 1 µs | Stale | 1 | 58,001 ns | **1 ns late** |

A failed sufficient condition alone would leave open whether the program could actually run late. [Boundary.overrun](../systems/Boundary.lean.inc) constructs the four executions using the exact guest. It also checks the rejected manifest and proves that no change of reservation length can make the original deadline true under that target model.

To reproduce the constructive proof and finite simulation in a kit, run

```sh
python tools/systems.py --kit --verify
node research/system.mjs --kit --check
```

The simulator executes the original and a counted copy of each actual guest. A separate event calendar covers every integer offset of one contiguous interruption pattern, including 105,000 jobs for the three-task deployment. The model theorem is stronger than this finite experiment. See [the recorded results](../research/results/deadlines.json).

## Where a real target needs evidence

1. Establish worst-case CPU demand from the deployed binary, ISA, memory system, clock rate and execution engine. Include all host and device interface work up to the named endpoint. Exclude initialization only if it cannot recur during operation.
2. Bound release latency and prove service availability under interrupts, contention, other tasks, page residency, frequency changes and any virtualization. A desktop trace can falsify an assumption. Its largest observed value cannot establish a universal bound.
3. Validate coherent inputs, timing metadata, dispatch policy, publication and the intended fallback on that host. Bound its full memory needs separately. Recheck after changes to code or configuration.
4. For a physical deadline extend the argument through [communication](routes.md) and [device visibility](domain.md). A [separate guard](guard.md) may still be necessary when a task, host or network stops.

The system proof uses a modeled WebAssembly machine. It supplies neither a hardware WCET analysis nor a safety certification. The explicit assumption list is part of the result.
