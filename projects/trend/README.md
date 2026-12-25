# End-to-end data dependencies across periodic tasks

[Compare the histories online](https://ox24.github.io/clockwing/history.html) · [Proof rules](../../docs/history.md) · [Alternative restart policy](../restart)

A classifier reports whether a sequence is rising, falling or stable. It compares two observations. Its most recent input can meet a 978 µs freshness requirement while an observation taken 1,978 µs ago still determines the answer.

The three programs are independent Clockwing functions. You can test them with ordinary values, connect them with two mailboxes or check their processor reservations. All times are hypothetical. Use simulated I/O only.

## Write and test the functions

[Observe](observe.cw) sends a byte. [Difference](difference.cw) retains the previous byte in a private cell and returns the signed change. [Classify](classify.cw) returns a typed result. A change of exactly 12 in either direction is stable. A larger change is a rise or fall. The fourth value, `Trend.Unknown`, is reserved for fault handling.

Run these commands from this directory with a trusted Clockwing executable on your path.

```sh
clockwing eval difference.cw 'difference(15)' 'difference(255)' 'difference(128)'
clockwing eval classify.cw 'classify(-127)'
clockwing test difference.cw difference.cwt
clockwing test classify.cw classify.cwt
```

The first command returns 15, 240 and −127. The initial cell holds zero. Each successful call updates it. The next command returns `Trend.Falling`. Neither function needs the network to run its unit tests.

## Trace the data through two mailboxes

[The route](trend.route) assumes independent processing resources, a shared time reference with up to 3 µs error per node, and a mailbox that retains the highest delivered generation. A value arriving exactly at the read is available. The first transfer takes 20 to 116 µs after handoff and the second 20 to 80 µs. The clock and transfer bounds require external justification on any real target.

| Function | Period | Nominal phase | Deadline | Maximum local response |
|---|---:|---:|---:|---:|
| `observe` | 500 µs | 40 µs | 80 µs | 38 µs |
| `difference` | 750 µs | 200 µs | 120 µs | 50 µs |
| `classify` | 1,000 µs | 410 µs | 150 µs | 102 µs |

```sh
clockwing route trend.route
clockwing route trend.route --lineage first.trace
clockwing route trend.route --lineage second.trace
clockwing route trend.route --replay lost.trace
```

In both successful replays the middle task reads source generations 0, 1, 3 and 4. Generation 2 is superseded before the third read. At the final handoff, the classifier uses the difference between generations 3 and 1.

| Event | Time | First trace | Second trace |
|---|---:|---:|---:|
| Generation 1 sampled | 537 µs | 0 | 255 |
| Generation 3 sampled | 1,537 µs | 128 | 128 |
| Third difference computed and handed off | 1,753 µs | +128 | −127 |
| Third classification handed off | 2,515 µs | Rising (3) | Falling (2) |

The two traces differ in just the older byte. Its age at handoff is 2,515 − 537 = 1,978 µs. The age of the newer byte is 2,515 − 1,537 = 978 µs. The original `--replay` format reports the current sample age. `--lineage` adds both age endpoints. The `history` bound in the route covers earlier dependencies during uninterrupted successful execution. In the function declaration `history 1` counts previous calls. In the route `history 1978` counts microseconds.

Try reducing the final history limit by 1 µs in a copy of `trend.route`. All local deadlines still hold. The route checker rejects the stricter requirement at job 2. Increasing the upper delay of the first wire by 1 µs instead makes the selected generation ambiguous.

The [loss trace](lost.trace) drops generation 6. The middle task detects the sequence error and resets its history. The receiver reports an invalid input and returns `Trend.Unknown`. The next difference starts from zero. The history proof assumes successful operation. A real application must separately justify any policy that permits resuming after a reset.

## Check the proofs

```sh
clockwing route trend.route --verify
python check.py --cli clockwing
python check.py --cli clockwing --proof
```

The first command checks local obligations and the generated route certificate. The second runs the examples, checks every possible value of the older byte at a fixed new value of 128, and tests timing, loss and memory boundaries. Exactly 116 old values produce a rise, 25 produce a stable result and 115 produce a fall.

The third adds a source-level proof with Lean 4.19 and Z3. Run this only with a trusted compiler and trusted local proof files. The script combines the three compiler-generated library proofs, the route proof and [the external specification](Trend.lean.inc). Lean checks the source bytes, the full input domains, return values and state updates. It also checks which generation each mailbox selects under the specified arrival model. The two example histories witness that the older reading can affect the final result.

The negative test changes the threshold from 12 to 11 in the implementation and its contract. The altered program satisfies its own contract. [The counterexample proof](Trend.reject.lean.inc) establishes that it disagrees with the original requirement at a change of 12. This is a proved difference in behavior.

## Check a shared processor separately

[The alternative deployment](shared.cws) uses the same sources and profiles on a single processor. It budgets one WebAssembly page per program and permits 1,000 ns of lost service in every 5,000 ns window. Processor prices and service intervals use nanoseconds. The route uses microseconds.

```sh
clockwing system shared.cws
clockwing system shared.cws --verify
```

The minimum separation between reservations is 7,388 ns. As a boundary test, `check.py` creates a temporary copy with a 417 µs classifier phase and a 1,888 ns exit charge. Two reservations then meet exactly. Raising the exit charge to 1,889 ns creates a 1 ns conflict. Reducing the memory from 196,608 bytes to 196,607 bytes also fails admission.

The processor proof establishes local service and reservations under the supplied assumptions. The route proof uses independent execution resources and stated transmission bounds. Neither proof establishes that a physical network, processor or combined deployment supplies those bounds.
