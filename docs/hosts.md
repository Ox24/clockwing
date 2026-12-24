# From a trace to a controller

## Two runtime boundaries

1. **Development host.** Parse source, verify static conditions, explore states and emit code here. The CLI and browser may allocate memory. Keep them outside the periodic thread.
2. **Target.** One task image, one persistent Machine and a synchronized snapshot per instance. The kernel uses `no_std` and no allocator. All valid scans use bounded loops over immutable instructions or fixed arrays. The program and its Machine must stay paired. Treat raw instruction lists as trusted compiler output. Never load arbitrary opcodes, indices or restored state.

```sh
cargo run -q -- build examples/diverter.cw profiles/pac.host > task.rs
rustc --edition 2021 --crate-type rlib task.rs
cargo run --example line
```

The generated file exports `TASK`, `PERIOD`, `PHASE` and the kernel. The [standalone test host](../tools/runner.rs) and [two-source simulation](../examples/line.rs) show the calling convention. A supervised host follows this sequence.

```text
before start    allocate buffers, initialize Machine and establish safe outputs
at release      acquire stable frames and record snapshot time
                decode process fields, status, age upper bounds and generation
                pending = machine.prepare(task, input, stamp)
before commit   result = pending.finish(time_since_release)
                publish result.output as one coherent image, record result.fault
after scan      export bounded diagnostics from a lower-priority context
```

Use a monotonic clock. Round observed elapsed time and age up. Guard timer wrap or invalid readings before conversion to u32. Use the same time origin for start and elapsed. Record age conservatively at the snapshot with the relative clock uncertainty accounted for. A late read or delivery can violate the assumed profile even when an individual scan passes the final gate. Monitor the assumptions independently. Include all readout, guard, publication and transport costs up to the claimed endpoint. If publication can fail, block or occur late, the host must supervise that outcome. State advances at the logical handoff, before external acknowledgement. This interface cannot retract a bus write.

## PLC or PAC process data

Start with the [capture walkthrough](captures.md) for a runnable input and output mapping, counter rollover, clock uncertainty, missing packets and restart behavior. This is a replay of stable driver buffers. No physical bus is accessed.

The [adapter](../kernel/src/io.rs) takes immutable host snapshots, with one field for each declared input, in order. A field names the zero-based frame number, byte offset and either a bit index (least significant bit 0), signed little-endian 16-bit word or signed little-endian 32-bit word. The adapter checks widths, offsets, count, driver status and generation, and propagates the greatest reported age. The host must bind each profile link to the intended frame, use the correct endianness and supply all expected frames. The core cannot infer a correct wiring map from values.

For the simulated diverter the eye sensor is bit 3 of byte 0 in frame 0. Axis ready and blocked are bits 0 and 4 of byte 1 in frame 1. The logical output bytes map to bits 2 and 3 of a mock command word. The reset command is 8. This mapping is illustrative and specific to the example.

| Fault | Number | Host interpretation |
|---|---|---|
| Ok | 0 | Candidate accepted |
| Invalid | 1 | Incomplete image, mapping failure or invalid driver status |
| Sequence | 2 | Received generation differs from independent expected generation |
| Input | 3 | Value outside its declared input domain |
| Arithmetic | 4 | Defensive checked arithmetic failed |
| Assertion | 5 | Internal property failed |
| Clock | 6 | Elapsed time precedes start |
| Late | 7 | Insufficient reserved time for publication |
| Stale | 8 | Oldest sample would exceed its age limit at handoff |
| Precondition | 9 | Input combination or old state violates a requirement |
| Postcondition | 10 | Staged result violates a guarantee |

Invalid status and generation take priority, then the first instruction fault, then clock, deadline and age. On every fault the kernel resets all retained state and substitutes the full declared fallback. A repeated counter can pass if the host repeats its expected value. Advance the expected generation from an independent release counter, check wrap and restart identity, and reject old sessions. No anti-replay network protocol is implied.

### When the task or host stops

The [independent output guard](guard.md) is a clocked reference design with a Rust simulator and generated Verilog. The sampler qualifies the snapshot at nominal release and must pin those bytes for the controller. The controller finishes and transfers the full result to the guard by the cutoff. The guard owns the visible image and chooses it at a fixed handoff. A halted CPU cannot implement this role by calling the simulator itself.

There are three distinct events to observe during validation. A task may finish successfully, a guard may accept the submitted result and a field device may then apply it. Record all three times against a common reference and include uncertainty, mapping and device latching in the requirement. Reinitialize task state under supervision after a guard trip. Prevent prior sessions from reappearing after reset.

### Synchronized device register

The [device interface](domain.md) adds a generated Rust controller, a C ABI, an explicit receipt and a model of the latch. A time-stamped shadow image can miss its intended event. Try [a lost fallback](https://ox24.github.io/clockwing/domain.html) and compare the offered image with the selected command. To reproduce the CPU and ABI tests without a fieldbus, use [the host harness](../tools/devices.py). The [Cortex-M4 experiment](domain.md#arm-experiment) runs the actual freestanding code on synthetic inputs.

### EtherCAT integration plan

[The IgH status adapter](../hosts/etherlab.h) maps the 1.7.0 header types to the offline controller. It relies on separate source generations, clock evidence, continuity and snapshot ownership. The prototype reads host-provided process images offline. There is no live EtherCAT master. For an isolated future test stand, use the [IgH application interface](https://docs.etherlab.org/ethercat/1.7/doxygen/group__ApplicationInterface.html) as the driver boundary.

- During initialization configure devices and process data, register PDO entries, validate offsets and expected widths, configure clock synchronization and activate the master. Keep device configuration outside the scan.
- At each cycle receive and process the domain. Check working-counter completeness, expected devices, operational state, link health and synchronization. Snapshot the mapped bytes coherently. A complete working counter alone cannot establish sample age or application-level generation.
- Map the input fields to the task. After the final check, stage all outputs in a shadow image, preserve unrelated bits and publish coherently. Queue and send the domain under a measured tail budget. Include field-device latching if the deadline refers to actuation.
- Treat traffic monitoring as a separate layer. In [Beckhoff’s watchdog documentation](https://infosys.beckhoff.com/content/1033/el6695/1036979339.html) successful process data communication refreshes the SyncManager watchdog. A working transport could still resend an unchanged application result. Verify the computation ticket independently and consult the exact device documentation.
- Validate missing devices, communication loss, clock steps, stale generations, bus overruns, loss of synchronization and return to service. Use an independent hardware watchdog and validate fallback polarity on a safe test fixture. Stop if device semantics or timing assumptions are unknown.

### Distributed services and containers

The [multi-rate route](routes.md) provides a runnable three-service example, an age proof for every release, a finite-history check and fault propagation after a missing packet. This case assumes separate execution resources per service.

Keep cyclic I/O in one owner. Use bounded latest-value slots for the modeled links. Message envelopes need a session identity, generation, timestamp, health and payload. The host must detect torn snapshots, lost or reordered messages, invalid timestamps and drift. A FIFO backlog or arbitrary event source has different semantics. Convert an event source to a periodic sample with an explicit expiry policy before applying these rules. Treat a redundant link or multicast as a new timing analysis.

Pin executable, kernel, CPU, topology and deployment configuration. Investigate priority inversion, CPU throttling, IRQ placement, cache contention, page faults and power states. Prefault and lock memory where appropriate. Separate logging, metrics and orchestration. Use [rtla timerlat](https://docs.kernel.org/tools/rtla/rtla-timerlat.html) and end-to-end timestamps on the target to seek violations under idle, loaded, thermal, communication-loss and recovery scenarios. Record maximum observed latency, misses and trace loss. A finite run cannot certify a WCET bound.

## WebAssembly

Run `python tools/build.py --verify` to produce a separate `dist/NAME/task.wasm` and `direct.wasm` per example. The [direct backend](wasm.md) has one private page, a forward-only instruction subset and [a downloadable Lean certificate for values and costs](refinement.md). The Rust-derived `task.wasm` target has no imports. The build fixes linear memory at two 64 KiB pages and reserves 64 KiB for stack. Each single-threaded instance owns one Machine. Do not share or mutate its exported memory directly.

| Export | Meaning |
|---|---|
| `word(index)` | Inspect one unsigned CWV1 word as an i64, or −1 on an invalid index. JavaScript receives a BigInt. See the [object format](object.md). |
| `put(index,byte)` | Supply the logical input bytes. Clear stale bytes between frames. |
| `begin(expected,received,valid,age,start)` | Take a snapshot and compute a staged scan. Valid must equal 1. |
| `finish(elapsed)` | Complete the pending transaction, return a fault number. |
| `get(index)` | Read the last published output byte. |

An invalid index or call order returns −1. A successful `put` or `begin` returns 0. Use a single host thread. Discard trapped instances and reinitialize under external supervision. The [Node test](../tools/differential.mjs) exercises the actual ABI. The browser runs the compiler and simulator. Its [path experiment](https://ox24.github.io/clockwing/lab.html?task=diverter#paths) also executes the direct binary alongside an instrumented copy. Browser timers, JIT warmup, garbage collection and host scheduling are outside the target timing model. For a future deterministic engine, preinstantiate or AOT-compile, forbid unexpected imports and growth, bound stack and engine work, and re-establish costs for the exact module and platform.

For a checked transfer, count actual byte puts and gets. Supply separate overhead bounds before and after the clock reading. Use the [clock rules](refinement.md#host-clock-rules) when converting nanoseconds. A correct opcode count does not establish an engine price. A target analysis must include memory residency, dispatch, helper code, clock conversion, interference and the chosen delivery endpoint. A profile for the Rust register kernel does not by itself establish these facts for a Wasm engine.

## A clocked controller

For [delays and edge detection](clock.md), preserve a local monotonically increasing job ID and the actual offset of the coherent snapshot from nominal release. Check the incoming generation first. When rates differ, the selected incoming packet may repeat or jump. A missed local release must still produce a gap in the ID presented to the kernel. A fresh epoch requires resetting the machine with the supervisor. There is no implicit wrap from the last 32-bit ticket to zero.

For in-process integration use `program.bind(&profile)?` before allocating the machine. The CLI and standalone targets bind the same jitter and work limits into the controller. A late observation raises `Clock`. Work above the admitted price, including the reserved tail, raises `Late` even if the relative deadline alone would pass. Time the handoff itself independently. A large final copy, driver stall or interrupted bus after the last clock check remains outside the kernel's control.
