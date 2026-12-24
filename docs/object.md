# From a checked instruction list to a controller

The compiler emits one immutable sequence of 32-bit words. Its tag is `CWV1`. The Rust target expands this sequence in a constant initializer. There is no loading, allocation or decoding on a scan. The table contains only the task and the timing values needed on the target. Communication bounds, deployment assumptions, algebraic proofs, names and line numbers stay in the development files.

## Reproducing the comparison

Run `python tools/build.py --verify`. For each task the script emits a proof, an independent Rust rendering of the image, a standalone native runner and a WebAssembly controller. These comparisons apply to the native and Rust-derived Wasm targets. The [direct backend](wasm.md) exports a copy of the same words for inspection and executes separately emitted instructions.

1. In `Scan.lean` and `Timing.lean`, the Lean layout predicate recomputes input reads, state accesses and output writes from the instruction list. It compares field widths, addresses, ranges, initial values and fallback values to separate declaration tables. It checks bounds and disjointness within each namespace. Both lists use the same generator.
2. In `Timing.lean`, `Instance.image_matches` proves the concrete `objectWords` equal the result of [Lean's encoder](../proofs/IR.lean) on that list and the specified timing parameters. This equality uses kernel reduction. The [Rust encoder](../src/object.rs) constructs the actual vector separately.
3. The [expander](../kernel/src/image.rs) builds a static table of kernel instructions. The binary comparison reads the original words from the native test runner with `--words` and the WebAssembly module with `word(index)`, then checks them against the exact numeric list from the Lean instance.
4. [Round-trip tests](../tests/image.rs) check every instruction form, including signed limits and infrequently used addresses. The execution test also compares all 128 output bytes and the status for 10,000 scans of each example.

Run `python tools/adversarial.py` to try changing only one address, one initial value or one timing word. A single-field change can be well typed and still disagree with its declared contract.

## Word format

A word serialized as four bytes uses little-endian order. The first seven unsigned words are `0x31565743`, period, phase, relative deadline, freshness, reserved commit time and instruction count. The following four-word records occur in register order. Record zero writes register zero. The low byte of the first word is the tag, followed by bytes A, B and C. The other three words carry signed, two’s-complement values, except for the unsigned timing fields of tag 13. Unused fields in the canonical encoding are zero.

| Tag | Operation | A | B | C | Data words |
|---|---|---|---|---|---|
| 1, 2 | Input byte or i32 | byte offset | | | low, high, 0 |
| 3 | Read old state | cell | | | low, high, initial |
| 4 | Literal | | | | value, 0, 0 |
| 5 | Invert Boolean | register | | | |
| 6 | Select | condition | yes | no | |
| 7 | Stage next state | cell | register | | low, high, 0 |
| 8, 9 | Write byte or i32 | byte offset | register | | low, high, fallback |
| 10, 11, 12 | Assert, require, ensure | register | | | |
| 13 | Read local clock, slot 0 only | | | | profile jitter, source jitter, work including tail |
| 16–29 | Binary expression | left | right | | |

[Clocked programs](clock.md) additionally use cells 14 and 15 for the active flag and last local job. Those two cells start at zero and reset on any failed scan. The job preserves all 32 bits. Tag 13 admits a profile jitter no greater than the source jitter, which must fit a signed 32-bit value and be below the deadline. The work limit is unsigned and includes the tail. It must fit the remaining time after profile jitter. The format of programs without a clock is unchanged. Earlier tools reject tag 13.

In order from 16, the binary operations are addition, subtraction, multiplication, division, minimum, maximum, equality, inequality, less, less or equal, greater, greater or equal, conjunction and disjunction. Boolean inputs and outputs use one byte in the logical image. A physical bit mapping belongs to the host. A full table uses `7 + 4 × 256 = 1,031` words. This is separate from the machine's 1,280-byte mutable workspace and the size of the expanded read-only instruction array. The compiler can eliminate unused constants.

## Checking the instructions themselves

For direct modules the [translation validator](../validation/README.md) goes beyond reading the table. Starting from the separate Lean reference, it compares the executable WebAssembly instructions to an independent CWV1 step. Changing the code and retaining an unchanged table is a [negative control](../validation/test_validation.py).

[`clockwing refine`](refinement.md) also checks the complete direct file with Lean. It relates the table, logical instruction list, raw bytes and observed calls. It checks executable code and data separately so a correct table cannot excuse a different deadline instruction. This result applies only to the closed direct backend.

## Remaining trust

The CWV1 comparison alone checks a data representation. The executable kernel, Rust constant evaluation, frontend, proof generators, optimizer, linker and the actual target are outside the equivalence claim. A malicious program could present one table for inspection while executing another. Independently build from reviewed source and bind the release to the intended host configuration. The expander is for compiler-produced constants. Never treat it as a validator or a dynamic loader for arbitrary words.

## Process image ownership

A CWV1 port address refers to the logical image. A separate [domain](domain.md) declares the physical address, bit position and source. `Device.listing` uses the same words as the timing proof. `Device.mapping` and `Device.exclusive` establish layout coverage and pairwise separation. [Rank](../devices/Ports.lean.inc) also fixes the expected physical positions independently, so a coherent but incorrect reassignment is detectable.
