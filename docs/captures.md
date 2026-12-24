# Replaying cyclic process images

[Run the example in a browser](https://ox24.github.io/clockwing/lab.html?task=diverter&file=bus) or use the CLI. This is an offline capture format for periodic controllers. It does not open a device, send a packet or implement an EtherCAT master.

```sh
cargo run -- bus examples/diverter.cw profiles/pac.host traces/diverter.bus
```

The [capture](../traces/diverter.bus) models two producers, a photoelectric sensor and a motion controller. The supervisor supplies the nominal cycle and active session independently of the frames. A receiver extracts three Boolean inputs, runs the task once, then stages two commands at different bit positions in a shared output byte.

## Mapping

```text
domain 1
read detected eye 0 bit3
read ready axis 1 bit0
read blocked axis 1 bit4
write divert 0 bit2
write inhibit 0 bit3
```

The domain size is the number of outgoing bytes, from 1 to 4,096. A read maps a named input to a named link, byte offset and wire type. A write maps a named output to a byte offset and wire type. Each port needs exactly one mapping. Every declared link participates in the age and generation checks.

- `bit0` to `bit7` refer to the bits of a byte, from least to most significant. Use these for Boolean ports.
- `i16` and `i32` refer to signed little-endian words. Input words are sign-extended. An output that can exceed the wire range is rejected at setup, even if the current data fit.
- Input signals may share a source. Output fields may share bytes only when their bit masks are disjoint. The output plan checks the complete mapping before processing rows. It copies the supplied prior domain into a separate shadow buffer and modifies only the mapped bits.

## Rows and faults

```text
#    cycle session start gate prior   eye           axis
scan 1     7       5     48   81      7/1/1000/08   7/1/960/0001
scan 2     7       5     48   81      7/2/2000/08   7/2/1960/0001
```

Each row starts with `scan`. The fields are a 64-bit cycle, 32-bit session, wake offset, elapsed time at the publication guard, prior output bytes in hex and one token per link in **profile order**. The first cycle can be nonzero. An unsigned timestamp must represent every nominal sample, so the example starts at cycle 1 to allow the negative axis offset.

A normal token has the form `session/sequence/sample_us/hex`. The sequence is the low 32 bits of the cycle. The timestamp is the producer's nominal release label, `cycle × period + link_epoch`. It is checked independently of the counter. This detects a frame from a prior counter wrap when the 64-bit label is available and trusted. A dash means a missing message. An exclamation mark represents an unhealthy channel, including reported loss of synchronization. The simulation assumes a common time origin and an independent supervisor. A session number is a restart indicator. It provides no authentication.

At cycle 1 the consumer reads at `1,000 + 180 + 5 = 1,185` µs. With ±15 µs clock uncertainty, the sensor age is bounded by `1,185 + 15 − 1,000 = 200` µs. For the axis this gives `1,185 + 15 − 960 = 240` µs. The gate uses the larger value and adds `48 − 5 + 10 = 53` µs through handoff. The final bound is 293 µs, within the 420 µs contract.

| Cycle | Observation | Command byte |
|---|---|---|
| 1 | First good sample | `89` |
| 2 | Second good sample, allow diversion | `85` |
| 3–5 | Old sequence, missing link, unhealthy driver | `89` |
| 6–9 | Restart, old session, wrong timestamp, truncated payload | `89` |
| 10 | Gate would overrun the deadline after the reserved tail | `89` |
| 11–12 | Two consecutive valid samples after reset | `89`, `85` |
| 13 | Blocked bit set | `89` |

The prior byte `81` sets bits 0 and 7. Both survive every row. The second sample sets bit 2 and clears bit 3, giving `85`. Replace the second axis payload `0001` with `0011` to set the blocked bit and observe `89`. The table shows hexadecimal values. A normal inhibit and a fault fallback can produce identical bytes. Inspect the fault as well as the command.

## Host contract

The [receiver and output plan](../kernel/src/process.rs) use fixed storage. Text parsing, capture replay and formatting allocate on the development host. On the cyclic path, prepare stable packets, call `receive` for every required link, gather the complete snapshot with `io::snapshot`, and call the scan's prepare and finish functions. The planned output mapping must stay paired with that task. Stage the resulting logical output into an independently owned buffer. The host must publish the complete buffer without tearing. Budget this work in the tail, including an independent watchdog and any required device latch.

The replay adopts a conservative restart policy. The first ever row starts from initialization. A change of session, skipped or repeated cycle, or wake offset beyond the profile limit forces a fallback and reset. Subsequent consecutive rows can run again. Metadata errors and short frames reject the current snapshot. The detail column identifies the first host or link issue. A dash in the age column means no complete valid snapshot. A single row need not diagnose every simultaneous fault. The replay has no model of plant recovery. A supervisor must supply any manual reset or latched interlock.

The Lean lemma `packet_age` states that the conservative age at the read, plus the time to the final guard and the reserved tail, bounds physical sample age at handoff. Its hypotheses include a valid clock envelope, a past sample, coherent timestamps and a bounded tail. They cannot be inferred from a packet alone. The driver must invalidate data when synchronization, the session source or the snapshot becomes untrustworthy.

A packet label is the nominal producer release in this model. Hardware that timestamps at a different event, queues samples, changes sampling rates or uses unsynchronized clocks requires a different association and age analysis. For a live bus, also read the [PLC and PAC host requirements](hosts.md).
