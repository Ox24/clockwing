# Restart, loss and recovery

[Run the examples](https://ox24.github.io/clockwing/recovery.html) · [Language semantics](../../docs/recovery.md) · [Receiver](receive.cw) · [Sender](transmit.cw) · [Delivery proof](Link.lean.inc)

The programs answer three questions. Which child reads its initial values on this call? Which samples can produce the first valid difference? Under what service and delivery assumptions is that difference available by a particular time?

## Instance ownership

[parallel.cw](parallel.cw) calls two instances of `delay`. Each owns a byte and a nested instance of `retain`. A restart of the left parent reaches its child. A restart of that child leaves the parent alone. [Parallel.lean.inc](Parallel.lean.inc) specifies the output over every completed history and checks the independence of the right-hand branch. The first call after an entry fault uses the initial state on both sides.

```sh
clockwing test projects/recovery/parallel.cw projects/recovery/parallel.cwt
clockwing trace projects/recovery/parallel.cw 'parallel(15,100,false,false)' 'parallel(28,101,false,true)'
```

## Message policy

The sender consumes a byte and a Boolean epoch request. It marks the first packet after startup, a fault or a request. Marked packets carry serial zero. The following packets advance modulo 256. The fallback says the packet is missing. The receiver accepts a present trusted start marker at any serial so that a different sender can join the protocol.

| Observation | Ordering state | Stored sample | Published change |
|---|---|---|---|
| Missing | Keep | Clear | None |
| Present start | Accept and leave hold | Replace | None |
| Present unmarked while held | Keep waiting | Clear | None |
| First observation after initialization | Accept | Replace | None |
| Duplicate, distance 0 | Keep | Clear | None |
| Next, distance 1 | Advance | Replace | New minus old, if a sample was saved |
| Gap, distance 2 to 127 | Advance | Replace | None |
| Ambiguous, distance 128 | Hold until a present start or root reset | Clear | None |
| Stale, distance 129 to 255 | Keep | Clear | None |
| Failed activation | Reset | Clear | Fault fallback |

The serial test uses the [half-range ordering convention](https://www.rfc-editor.org/rfc/rfc1982.html#section-3.2). Epoch markers are trusted control events. A real system needs to protect their integrity and reject replay. The code does not authenticate packets. A missing packet and a skipped invocation are different. If the receiver does not run, it cannot update state or report loss.

The [receiver proof](Receiver.lean.inc) establishes the following properties about actual source definitions.

* `every_history` gives the entire successful output history starting from any seed. A failed activation cuts that history and the next one starts cold.
* `first_publication` characterizes the two consecutive successful observations that can yield a change. The earlier must have been accepted. The later must be present, unmarked and one step ahead. `first_difference` proves the exact subtraction.
* `generations` connects that rule to source indices when their signed separation is strictly between −128 and 128 within one epoch. The observation 41 then 42 is also possible after a gap of 257. `aliases` proves the ambiguity for every base index. A byte counter alone cannot exclude it.
* `hold` and `no_bound` exclude publication over arbitrarily long unmarked histories from a held state. The conclusion assumes no intervening root reset. `first_after_fault` checks the first usable pair after a cold reset.

Remove just `restart if status != Status.Next` from a copy of the receiver. The [two-call test](gap.cwt) supplies serials 17 and 19 with values 10 and 250. The changed program tries to publish 240 despite the gap. Its postcondition fails at slot 136. `Recovery.test_missing_restart` reproduces the failure with the native compiler and independently checks the negative claim in Lean. Removing the postcondition as well permits the incorrect value.

## From delivery to an age bound

Two independent processors release one job every millisecond. Times below are integer microseconds. The sender’s nominal release is `1000k`. The receiver’s is `1000k + 244`. Either actual release can move by up to 5 µs on a common time base. The receiver samples at wake, zero to 10 µs after release. Transmission takes 0 to 100 µs after the sender’s handoff. A mailbox retains the greatest delivered **source generation**, with ties at a read counted as delivered. This mailbox is an environmental requirement. It cannot be implemented for arbitrary outages using only the eight-bit counter.

The [sender profile](../../profiles/local.host) and [receiver profile](receiver.host) assign illustrative prices. The charged responses are 134 µs and 310 µs, including wake and commit, against deadlines of 150 µs and 350 µs. Clock errors and transport delays are separate link assumptions. The two profiles specify no imported channels.

For one generation to be visible, its latest arrival must be no later than the earliest read. With a receiver offset `p`, this gives `5 + 134 + 100 ≤ p − 5`. The earliest following arrival must be strictly later than the latest read, so `p + 5 + 10 < 1000 − 5`. Both inequalities hold exactly for the 736 integer offsets from 244 through 979. The inequalities concern an abstract range of permissible delays. A counterexample at the edge need not be physically attainable on any particular device.

| Offset (µs) | Allowed event order | Consequence |
|---:|---|---|
| 243 | Read at 238, target arrives at 239 | Too early |
| 244 | Read at 239, target arrives at 239 | Target visible |
| 979 | Last read at 994, earliest successor at 995 | Target still newest |
| 980 | Read at 995, successor arrives at 995 | Successor already visible |

[Link.lean.inc](Link.lean.inc) checks both sources in a single verification session. `Sender.emitted` proves the two packet images when the first call requests a new epoch. `RecoveryLink.endpoints` independently reconstructs both programs and checks the local timing constants against their actual instruction sequences. `exact` proves the general interval criterion. `deliver` handles every other generation, allowing it to be absent. `composed` combines those facts, the four mapped fields and the receiver result.

Assume that the marked packet and its successor are delivered intact at the two generations following a disturbed release and both endpoint calls succeed. Let the marked sender generation be `k`. The latest output is `1000(k+1) + 244 + 5 + 310`. The earliest disturbed receiver release is `1000(k−1) + 244 − 5`. The result is available within **2,320 µs**. It is the second sample minus the first. Their maximum ages at publication are 564 µs and 1,564 µs respectively, measured from the earliest possible sample times. These bounds use 310 µs once. Adding another 10 µs of wake delay would count it twice.

There is also a simpler [deadline-only statement](Receiver.lean.inc). With exactly 2,000 µs between the disturbed and second receiver releases, and a 350 µs handoff deadline, the bound is 2,350 µs. Allowing independent release errors would add up to 10 µs to that statement. Neither argument establishes an unconditional bound on the duration of a network outage.

## Reproduce from a release kit

Run in a disposable copy with simulated I/O, from the kit root. For a built source checkout omit `--kit`.

```sh
clockwing test projects/recovery/transmit.cw projects/recovery/transmit.cwt
clockwing test projects/recovery/receive.cw projects/recovery/receive.cwt
clockwing simulate projects/recovery/receive.cw projects/recovery/receiver.host projects/recovery/receive.cwr
clockwing verify projects/recovery/transmit.cw --with projects/recovery/receive.cw
clockwing verify projects/recovery/transmit.cw profiles/local.host --emit checked-tx
clockwing verify projects/recovery/receive.cw projects/recovery/receiver.host --emit checked-rx
python tools/review.py projects/recovery/transmit.cw profiles/local.host checked-tx/program.wasm
python tools/review.py projects/recovery/receive.cw projects/recovery/receiver.host checked-rx/program.wasm
python tools/test_recovery.py --kit --full
node research/recovery.mjs --kit --check
node research/mailbox-recovery.mjs --kit --check
```

The grouped command checks source contracts. The Python test adds the application proofs. The independent reviews bind their respective source and profile to the exact WebAssembly bytes. The local replay at phase zero and the receiver at phase 244 have identical response costs. Their modules differ in a single byte in the data segment. Substituting the phase-zero file fails the independent review. The replay deliberately injects sequence and gate faults, including gate times outside the local price envelope. The guard’s fallback does not make an overrun timely.

The [disruption study](../../research/results/recovery.json) covers all serial pairs and 1,000 ten-release scripts. It schedules a start on release 8. After the last perturbed slot, release 5, the first available change arrived one period later in 188 scripts, two later in 691 and four later in 121. This experiment permits longer interruptions than the two-packet theorem. The [mailbox study](../../research/results/mailbox-recovery.json) separately enumerates 256,000 timing cases and 8,192 adjacent deliveries. The maximum is evidence about the stated model. No real-time kernel, fieldbus or physical clock was measured.
