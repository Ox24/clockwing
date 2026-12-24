# Which command reaches the device?

A [task](../examples/diverter.cw) defines what to compute. Its [host profile](../profiles/pac.host) bounds the time to hand the command to a transport. A [domain](../devices/diverter.domain) places the fields into a process image and accounts for the time from handoff to a specific device sampling event. Call that event a **latch**. The domain can model a PLC backplane, a synchronous network or a shared register with a periodic receiver.

[Run the experiment](https://ox24.github.io/clockwing/domain.html) · [Read the paper](../output/pdf/clockwing-latches.pdf) · [Inspect the C header](../hosts/clockwing.h) · [Check the proof](#from-a-guest-file-to-five-physical-bits)

This is an offline research prototype. No operation here opens a network adapter, drives a bus, writes to physical equipment or configures a safety function. The times in these examples are hypotheses. The host must provide independent evidence to use them.

## First run

From the repository root, use Rust 1.90.0 or a compatible toolchain. In a release with a CLI, replace `cargo run -q --` with `./clockwing` or `.\clockwing.exe`.

```sh
cargo run -q -- domain examples/diverter.cw profiles/pac.host devices/diverter.domain
cargo run -q -- domain examples/diverter.cw profiles/pac.host devices/diverter.domain --audit devices/diverter.csv
cargo run -q -- domain examples/diverter.cw profiles/pac.host devices/diverter.domain --replay devices/loss.csv
cargo run -q -- prove devices/rank.cw
```

Read job 3 in the [loss trace](../devices/loss.csv). The working counter is 5, below the configured 6. The controller offers fallback. The host hands it over in time, but no arrival is recorded. Byte 5 of the offered image is `89` in hexadecimal, meaning inhibit. The selected image still has `85` from job 2, meaning divert. Its source may now be 1,420 µs old. The engine reports separate issues for the rejected input, loss, held value, age, deadline and diagnostic bit.

Other useful boundaries in the same file are worth trying in the [browser](https://ox24.github.io/clockwing/domain.html?case=loss&job=9).

| Job | What changed | Consequence |
| --- | --- | --- |
| 5, 7 | A source label or the whole input generation is old | Publish a fallback offer and reset state |
| 9 | The write misses its transport bound but meets setup exactly | Report the delay and select the current value |
| 10 | Arrival is 1 ns later relative to its latch | Leave the selected value unknown |
| 11, 12 | Preparation exceeds its bound by 1 ns, then the next job arrives | Lock, with no transfer. The earlier value can persist even when its parity matches |
| 13 | A higher session restarts the sender | Initial application state and fresh timing history |
| 14 | Handoff is 1 ns late | Flag the receipt and lock future offers. An earlier transfer cannot be undone |

Use `--audit` on the loss log to make these issues fail a test. It emits the detailed report as part of the error. A well-formed file can contain invalid observations. `--replay` returns that diagnostic report even on invalid observations. Syntax errors, impossible records and an inadmissible configuration prevent either mode from running.

## A mapping with a clock

The grammar is line oriented. Spaces separate tokens. A `#` starts a comment. Numbers are unsigned decimal. The configuration is limited to 32 KiB. Specify the five timing and shape lines once each, a mapping for each port, and optionally one marker. Output lines can follow the same order as the declarations in the task.

```text
domain    <bytes> <stations> <expected working counter>
transport <minimum> <maximum>
latch     <offset> <uncertainty>
aperture  <setup> <hold>
limits    <release to latch> <sample age at latch>
read      <input> <source> <byte offset> <format>
write     <output> <byte offset> <format>
marker    <byte offset> bitN
```

- One domain is a stable snapshot of 1–4,096 bytes. Both counts on the `domain` line must be positive. The working counter depends on the configured exchange. Checking just the station count cannot establish the expected topology.
- Use `local` for a profile without links. Otherwise every input names a link and every link must be used. The order of source metadata follows the profile. There are at most 32 links.
- A mapping names a task port. The `at` address in the task is a logical **byte** in a 128-byte input or output image. Physical offsets are independent. `bit0` through `bit7` select one Boolean in increasing order from the low bit. `i16` and `i32` are signed little-endian words starting at a byte address. An `i16` field must cover the whole declared range. See the [mixed example](../devices/limit.domain).
- No two fields may own the same physical bit, including across input and output directions. The adapter starts from the coherent incoming bytes, modifies only the owned output bits and preserves the rest in a separate shadow image. The optional marker uses a dedicated non-actuating bit. It follows the parity of the expected job on every offered image, including a fallback.
- Timing values are integer microseconds. The two limits must be positive. The upper transport bound must cover the lower. The target offset is relative to the cycle origin and can describe a later event. A real device may have a smaller allowed range.
- A link's nominal sample time is its epoch relative to the current cycle. The earliest contributing source is the minimum nominal epoch minus the declared clock skew. With local inputs, static analysis uses the nominal release. Dynamic replay uses the actual read. Additional stored history needs a [separate bound](routes.md).

### Window and available work

Let `P` be the period, `φ` the nominal release offset, `R` the controller response including jitter and reserved handoff, `a..b` the transport range, `S,H` the setup and hold and `u` independent latch uncertainty. Let `D,F` be the two device limits and `e` the earliest source time. All terms below are microseconds.

```text
A = φ + R + b + S
B = min(φ + P + a − H − 1, φ + D, e + F)
A + u ≤ target ≤ B − u
maximum controller response with movable target = B − φ − b − S − 2u
```

A value can meet setup at equality. A subsequent write must clear the previous hold interval strictly. The 1 in `B` accounts for that strict comparison on the design grid. The exact window in [Latch.lean](../proofs/Latch.lean) quantifies over independent corners. The selection theorem applies the window to actual nanosecond instants. A correlation known to a device vendor could allow a wider interval than the independent box.

For Diverter, the CPU allows 180 µs but the device permits at most 77 µs of controller response. The example uses 74. At uncertainty 5 the available targets are 357–360. The central target 358 tolerates 6. Offset 361 exceeds the age limit by 1. Try [a program that fits its CPU deadline but misses setup](https://ox24.github.io/clockwing/domain.html?unit=stock#slot).

```sh
cargo run -q -- check devices/rank.cw profiles/pac.host
cargo run -q -- domain devices/rank.cw profiles/pac.host devices/rank.domain
```

Expect the second command to fail. The 66-instruction task needs 172 µs on that profile, exceeding the device ceiling by 95. The separate [Rank profile](../devices/rank.host) changes both release phase and assumed instruction cost. It needs 106 of an available 109. These numbers do not estimate the cost of WebAssembly instructions or of the generated native code.

## Stable snapshots and receipts

The [kernel](../kernel/src/domain.rs) implements a single-owner controller. Its cyclic path uses bounded arrays and slices. The Rust kernel has no allocator or unsafe code. It takes integer timestamps and leaves device and scheduler ownership to the host. A [C bridge](../hosts/bridge.rs) exposes the same controller with a small pointer boundary and one startup allocation.

```text
             coherent snapshot, prepared within budget
    Ready ─────────────────────────────────────────────► Waiting
      ▲                                                     │
      └──── matching receipt within the reserved tail ───────┘

    Stop or a failed receipt ⇒ Locked
    Supervised restart with greater session and job ⇒ Ready
```

1. Establish an origin, task instance, first job number and session. The nominal release in nanoseconds is `(job × period + phase) × 1000`. Each source time is `(job × period + epoch) × 1000`. Choose an initial job with nonnegative absolute timestamps. The adapter rejects arithmetic exhaustion.
2. At the read, hold one coherent snapshot of the complete process image, received identifiers and status. Supply healthy, synchronized, operational source evidence in profile order. Each remote source needs its own session, job, nominal timestamp and health. These labels are application evidence. A link flag alone cannot provide them.
3. Call `Controller::offer` or `cw_scan` once. The closing clock callback runs after preparation. The host must cover everything from the read stamp through that callback within the preparation budget. The tail covers the remaining checks, staging, any necessary synchronization and actual local handoff. No blocking, compilation or logging belongs on this path.
4. Only a successful offer permits transfer. Inspect `fault`. Zero means normal outputs. A nonzero value means the declared fallback and reset state, still requiring a receipt. A negative C return means **do not use either returned buffer**. Stop and involve the independent supervisor. A timely fallback offer can fail to reach the register just like any other write.
5. Associate exactly one receipt with the returned session and job. The completion time must be in the closed interval from `gate_ns` through `until_ns`. Use `handed` or `cw_handed` to record it. If transport cannot accept the image, call `stop` or `cw_stop`. Repeating a receipt, skipping it or sending the wrong job locks the adapter. A receipt records local handoff only.
6. A supervisor must independently establish safe outputs, drain older traffic, reestablish a time base and arrange an increased session and later absolute job before `rearm`. The controller clears registers and timed history. Restart does not clear a physical device register. An independent watchdog must address stalled senders.

A good snapshot can still contain invalid metadata. Down link, wrong station count, incomplete exchange, missing operational state, wrong counter, lost synchronization or replaced generation causes a rejected input. A torn snapshot cannot even supply a valid background image, so `Incoherent` stops transmission. A work or wake violation likewise stops the host because the response assumption has failed. See the [fault definitions](../hosts/clockwing.h) and [boundary tests](../tests/domain.rs).

### Nanosecond timer checks

The task clock rounds nanoseconds upward to microseconds. Subtracting two rounded readings can make a duration look up to 999 ns longer. The adapter tracks the first high sample in nanoseconds for each compiled delay. A premature decision produces `Clock / Resolution(k)`. On the first qualifying result a latest handoff beyond the declared response produces `Late / Response(k)`. Either selects fallback and clears history. This does not detect transitions between samples.

[Follow the failure](https://ox24.github.io/clockwing/domain.html?case=ticks&job=2) or compare [the timestamps](../devices/ticks.csv) and [proof](../proofs/Reading.lean). Two readings at 2 ns and 2,000,001 ns differ by 1,999,999 ns even though the rounded clock shows 2 ms.

## Record format

[Clean](../devices/diverter.csv), [loss](../devices/loss.csv), [signed words](../devices/limit.csv), [clock faults](../devices/ticks.csv) and [three-bit diagnostics](../devices/rank.csv) are small, unquoted CSV logs. Use the exact header. Blank lines and comments are invalid. Times are unsigned integer nanoseconds from one common origin. Jobs are consecutive across sessions and latch times strictly increase. Include all writes and sampling events affecting the part of the trace you analyze. Files stop at 4 MiB or 16,384 jobs. The browser has an additional 256 KiB combined request limit.

```csv
session,job,rx_session,rx_job,read_ns,gate_ns,handoff_ns,arrival_ns,latch_ns,stations,wc,link,complete,operational,synced,coherent,domain,sources
7,1,7,1,1200000,1244000,1254000,1340000,1365000,3,6,1,1,1,1,1,0800010000810000,7/1/1000000/1|7/1/960000/1
```

| Fields | Interpretation |
| --- | --- |
| `session,job` | Scheduled sender instance and absolute index. A higher session can follow a stop |
| `rx_session,rx_job` | Actually observed input identifiers. Change a field here to inject stale data |
| `read_ns,gate_ns` | Snapshot acquisition and end of preparation |
| `handoff_ns,arrival_ns` | Actual local receipt and arrival at the register. Use `-` for an absent event. Arrival needs a handoff at or before it. A stopped adapter cannot account for a transfer |
| `latch_ns` | Observed event at the device |
| `stations,wc` | Observed responding station count and working counter |
| `link,complete,operational,synced,coherent` | Independent flags, each `0` or `1` |
| `domain` | Hexadecimal snapshot with two digits per byte, in memory order |
| `sources` | `-` for local or `session/job/nominal_ns/healthy` per remote source separated by `\|`, in profile order |

Replay constructs the shadow bytes from the incoming image and task. It uses the logged arrival times to **infer** register contents under the hold model. The log does not include an independent measurement of those contents. A real observer would also need a coherent readback, its own timestamp, command record and slot identity to test that assumption.

The output shows sender status (`offer`, `detail`, `shadow`), local receipt (`handoff`), observed `transport` and `latch`, selected generation (`selection`, `selected_session`, `selected_job`, `selected_status` and `selected_image`), `response_ns`, `age_upper_ns`, `marker` and `issues`. It compares all arrivals in timestamp order. No FIFO is assumed in the diagnostic replay.

- Select the latest arrival at or before the latch minus setup. Report `Current`, `Held` or `Future` by job index. A future selection contradicts the intended slot. A late write can disturb later jobs as well.
- If any arrival lies in `(latch − setup, latch + hold]`, report `Aperture` with no inferred image. A tie for latest eligible arrival gives `Tied`. If there is no eligible write, `Initial` means the unobserved register is unknown.
- Compute response from the release of the **selected** job. Compute its input age only for accepted data. Fallback and unknown records leave it empty (`-`). For a selected valid sample held across `k` periods, the analytic upper bound grows by `k × period`.
- The marker verdict is `Match`, `Mismatch` or `Unknown` when configured, otherwise `-`. Job 12 in the loss example shows why `Match` alone cannot establish delivery. A strict audit fails on every row carrying any issue, including a fallback, even if the device would hold the same value.

## From a guest file to five physical bits

[Change the missing writes](https://ox24.github.io/clockwing/domain.html?signal=111100111100&mask=12#observe). Start from a known delivered closed command. At each subsequent slot the register takes the offered value or retains its old one. Every observation must match one of those two options. Count both if both match. Multiplying the counts gives the number of compatible delivery patterns. A zero factor contradicts the model. This calculation assumes a coherent reading at every slot, no other writers, no late arrivals, no reordering and no independent override during the observation.

For the default twelve writes, the commands alone leave 256 compatible delivery patterns. The parity bit reduces this particular count to two. Counting previous uses of each command modulo seven reduces it to one. The [constant command case](https://ox24.github.io/clockwing/domain.html?signal=000000000000&mask=127#observe) makes the three bits repeat and leaves two possibilities. These diagnostic bits are visible to an observer. The underlying safety and delivery policy remains the responsibility of the installation.

[Rank](../devices/rank.cw) uses a separate bounded counter per command and reserves tag 7 for fallback. The general theorem maximizes the number of distinct complete observation histories for a fixed command stream among fixed encodings with the same number of labels. It does not choose the most informative encoding under a loss distribution. The paper and the `tradeoff` proof give a counterexample.

| Question | Evidence |
| --- | --- |
| Which write meets setup, and how old can it be? | [Latch.lean](../proofs/Latch.lean) proves the exact timing window, its inverse and selection after losses |
| Which bits are modified? | [Domain.lean](../proofs/Domain.lean) models the patch. A generated `Device.lean` checks coverage, exclusivity, timing and preservation |
| What can a complete register log reveal? | [Register.lean](../proofs/Register.lean) proves mask counts, parity detection, aliasing and the number of labels needed for unique recovery |
| Does the counter rule use a fixed alphabet effectively? | [Labels.lean](../proofs/Labels.lean) proves maximality by comparing histories at each prefix |
| Can a timing witness realize every mask? | [Observation.lean](../proofs/Observation.lean) proves both directions between modeled time-stamped selections and the finite catalog of histories |
| Do these controller bytes compute the intended tags? | [Rank.lean](../proofs/Clockwing/Rank.lean) tracks five WebAssembly replies per scan through a finite series of accepted transactions. [Tracking](../devices/Tracking.lean.inc) checks the concrete plan |
| Are the intended physical bits in that catalog? | [Ports](../devices/Ports.lean.inc) specifies the independent decoder at bit positions 42, 43, 48, 49 and 50 and proves `Tracking.device` |

To regenerate from source with the [build dependencies](../README.md#build-and-reproduce), use

```sh
lake build
python tools/build.py --verify
python tools/tracking.py
python tools/check_tracking.py
```

To compare the proof downloaded in your browser, pass `--file PATH_TO_DOWNLOAD` to `tools/tracking.py`. In an extracted CLI release add `--kit`. The script regenerates the module, timing, layout and proof locally. It compares the bytes and sends only the local reconstruction to Lean. The check programs use only those regenerated files. Keep unfamiliar Lean source out of your build.

The [negative controls](../tools/check_tracking.py) exchange two logical output addresses, then separately exchange their physical mappings. Both programs remain well formed and both swaps change the second tag from 1 to 2. Generic compilation or layout checks pass. The independent contract fails at the relevant boundary.

The application theorem starts a new direct WebAssembly instance, receives Boolean input triples and assumes a particular admitted calling pattern with valid metadata. Each scan writes bytes 0–2, starts with matching job and generation, age 223 and offset 20, finishes at 96, and reads bytes 0–4. The sender advances independently of loss. The first command is known to have reached the device. A fallback resets the counter history, and recovery needs new initial evidence. The proof compares modeled output values across an uninterrupted run of normal scans. It uses the [restricted guest interpreter](refinement.md), a Lean bit mapping and a timed register. It does not verify the native Rust program, the C ABI, a WebAssembly engine, physical input labels or actual hardware wiring.

## C and EtherCAT experiments

Use Rust 1.90.0, a native C11 compiler (`gcc` by default, configurable with `CC`) and Python 3.10+. After building the release CLI, run these desktop tests.

```sh
cargo build --release --locked
python tools/devices.py
python research/latches.py --check
```

In a CLI kit omit the Cargo command and add `--kit` to both Python commands. From source the first script generates four controller modules in `dist/devices`, builds the dynamic library in a temporary directory, links [example.c](../hosts/example.c) and checks ten synthetic exchanges plus a stop and restart. In the kit the generated modules live in `devices/generated`. The second script exercises the [signed words](../hosts/words.c), [high-resolution timer cases](../hosts/ticks.c), loss masks and admission calendar.

To inspect the ABI on a different task, generate its `controller.rs` with `domain TASK HOST LAYOUT --rust`, save it using UTF-8, and compile it as the Rust crate `unit`. The library then links once per controller. For example, on a Linux development host with the preceding files in place, the following commands reproduce the shape of the test.

```sh
rustc --edition=2021 -O -Cpanic=abort -Coverflow-checks=yes --crate-name=unit --crate-type=rlib dist/devices/diverter/controller.rs -o dist/libunit.rlib
rustc --edition=2021 -O -Cpanic=abort -Coverflow-checks=yes --crate-name=clockwing_host --crate-type=cdylib -Clto=yes --extern unit=dist/libunit.rlib hosts/bridge.rs -o dist/libclockwing_host.so
gcc -O2 -std=c11 -Wall -Wextra -Werror -pedantic hosts/example.c dist/libclockwing_host.so -o dist/example
./dist/example
```

Read [clockwing.h](../hosts/clockwing.h) for the exact types. `cw_describe` returns ABI version, domain shape, marker position, size and timing fields. Keep one valid opaque handle per instance from `cw_create` through `cw_destroy`. Serialize every call and never reenter a handle from a callback. Keep buffers distinct, valid, aligned, of their specified length and stable for the whole call. The foreign interface cannot establish pointer validity, ownership, scheduling or callback latency. The kernel itself needs no heap. The desktop bridge allocates its handle at creation.

[etherlab.h](../hosts/etherlab.h) maps a processed IgH domain, master status and one expected slave configuration per station to these inputs. It checks link, complete domain status and operational states and passes on the observed counter and responding station count. The caller supplies independent synchronization and snapshot coherence evidence. The expected station list, mapping, generation and clock provenance must come from the deployment.

To repeat the header test, place the [pinned upstream header](https://gitlab.com/etherlab.org/ethercat/-/blob/16a51c3c3aa28641dcb6398f38a9337619cd26ab/include/ecrt.h) in a local include directory and run `python tools/devices.py --ecrt PATH_TO_INCLUDE`. The script checks the SHA-256 digest before compiling with the real declarations. On Windows the test supplies `struct in_addr` via Winsock. It compares all ten outputs with the plain C run. This exercises the status conversion without a master library or field traffic. See the [IgH interface](https://docs.etherlab.org/ethercat/1.7/doxygen/group__ApplicationInterface.html) and an [example of configurable device output timing](https://download.beckhoff.com/download/Document/io/ethercat-development-products/ethercat_et1200_datasheet_v2i2.pdf#page=53). A queue, watchdog, device-specific update mode or additional writer may require a different receiver model.

## ARM experiment

Install the cross target and Python packages in an isolated environment. The full experiment uses Rust 1.90.0, Unicorn 2.1.4 and pyelftools 0.32.

```sh
rustup target add thumbv7em-none-eabihf
python -m pip install unicorn==2.1.4 pyelftools==0.32
python tools/devices.py --arm
python research/arm.py --check
```

In a kit with generated artifacts, run `python research/arm.py --kit --check` after installing the prerequisites. [The harness](../research/arm.py) builds [a small freestanding batch](../hosts/firmware.rs) and [linker layout](../hosts/board.ld), checks load sections and executes Cortex-M4 Thumb instructions under emulation. The test maps read-only input, executable program memory, a separate output buffer and a 4 KiB stack. The harness compares all offers, local receipt decisions, packed bytes, input ages and handoff limits on six synthetic traces. It records binary digests, dynamic instruction counts and the lowest observed stack pointer in [arm.json](../research/results/arm.json).

Across 52 jobs the deepest observed displacement is 3,100 bytes, or 2,372 within a scan. These include the controller on the stack. On this target the controller occupies 1,472 bytes including the 1,280-byte VM. The host profile's `memory` check applies to the VM only. It cannot certify stack depth, firmware size, operating-system overhead, device buffers, interrupt context or the C bridge. The emulation has no real peripherals, competing tasks or cycle model. Use it to compare execution and find resource mistakes. Deriving an execution-time or stack bound requires additional analysis and evidence on a chosen target.

## Further checks

[Verification scope](verification.md) · [Task clock](clock.md) · [Output guard](guard.md) · [Recording a host capture](captures.md) · [Distributed routes](routes.md) · [Experiment records](../research/README.md)
