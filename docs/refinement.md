# What does this WebAssembly file implement?

Start with [the filter](https://ox24.github.io/clockwing/studies.html#wasm). One more microsecond of input age changes the second result from 350 to 0. The stale branch also costs one more WebAssembly instruction. The example runs the real controller alongside an instrumented copy. The proof checks the uninstrumented bytes.

[Inspect a controller](https://ox24.github.io/clockwing/lab.html?task=level#paths) · [Test a price](https://ox24.github.io/clockwing/lab.html?task=diverter&price=101#paths) · [Five-page note](../output/pdf/clockwing-refinement.pdf) · [Results and hashes](../research/results/paths.json)

## Check a download

Use the CLI from the same release as the downloaded files. Install Lean 4.19.0 and Z3 4.15.3 on your development machine. Put both on PATH and check `lean --version` and `z3 --version`. Run the following in a fresh directory with `clockwing` on PATH. The example uses the filenames saved by the web editor. Save both editor tabs and the controller and delivery proof from **Inspect the file and reproduce the proof** with the same program and profile.

```sh
clockwing refine diverter.cw diverter.host direct.wasm --check Delivery.lean
```

In a release kit, use its existing files. On Windows use `.\clockwing.exe` for `./clockwing`.

```sh
./clockwing refine examples/diverter.cw profiles/pac.host generated/diverter/direct.wasm --check generated/diverter/Delivery.lean
./clockwing price examples/diverter.cw profiles/pac.host 3 2 8000 3300 --check generated/diverter/Quote.lean
```

The first command compares the actual bytes with a fresh direct build and checks the regenerated proof. A mismatch reports the first differing offset counted from zero. The second regenerates that direct build and checks a concrete price ceiling. Both commands compare the entire supplied script before invoking Lean. Only the regenerated script goes to the checker. A proof file is executable source code. Review it before passing it directly to a theorem prover.

To build and check your own program in a source checkout, use a fresh filename for the module. Proof redirection assumes UTF-8, as in Bash or PowerShell 7.

```sh
cargo run -q -- wasm examples/diverter.cw profiles/pac.host my.wasm
cargo run -q -- refine examples/diverter.cw profiles/pac.host my.wasm
cargo run -q -- refine examples/diverter.cw profiles/pac.host my.wasm --lean > Delivery.lean
cargo run -q -- price examples/diverter.cw profiles/pac.host 3 2 8000 3300 --verify
cargo run -q -- price examples/diverter.cw profiles/pac.host 3 2 8000 3300 --lean > Quote.lean
```

`--lean` only writes a candidate proof. It quotes the supplied bytes even for a wrong file. A successful `refine` includes the admission, Z3 feasibility and one-step checks, the Lean register and timing checks and the direct backend proof. A successful `price --verify` checks all of these for an internally generated file and also checks the threshold. Neither command installs a controller. Inconclusive solver or tactic results produce no certificate of success.

## The claim to review

The core input to the proof is a concrete plan with typed instructions, published ranges, initial values and host limits. Read the source, `clockwing ir TASK` and the generated `Scan.program`. Confirm that the listing and the numeric host assumptions describe the intended controller. A correct proof of the wrong listing will still be accepted.

| Declaration in `Delivery` | What Lean checks |
|---|---|
| `same_listing`, `table`, `verified` | The register proof, logical table, field schema and local indices agree. The checked contract covers mathematical arithmetic, assertions and output ranges under its domain. |
| `exact_bytes` | Lean's lowering and encoder reproduce the whole file, including the private page initializer. |
| `parsed` | A reader that sees only the literal bytes recovers that lowering after reassociating sequences. |
| `artifact` | Every finite sequence of calls starting from the initial module agrees with the abstract protocol, including replies, busy calls and old or overwritten pending inputs. The paired cost bound holds. |
| `reachable` | Copies, preparation, matching publication and reads respect separate and joint counts when the state invariant holds. |
| `service` | Every idle prefix from the initialized file satisfies that invariant. The same execution has the stated status, fallback or accepted values, resource counts and conditional timing guarantee. |
| `maximum` | If present, a reachable two-scan witness attains the stated paired upper bound. |
| `simultaneous`, `saturated` | If present, a single transaction attains both call maxima. Every pair of valid byte address lists admits such a witness with full I/O charges. |
| `quote` in `Quote.lean` | For the specific transfer counts and fixed costs, every whole-nanosecond price fits both inequalities exactly when it is at most the reported threshold. |

The generic theorems use only Lean's standard library. The checker inspects the reported dependencies and rejects anything beyond `propext`, `Classical.choice` and `Quot.sound`. Z3 results are separate evidence and supply no Lean axioms. The witness search tries a priming scan and a second job on a zero image. If a valid program requires another input, an upper bound may be all that is proved. A failed search does not show the bound is loose.

## How a contract tightens the count

The [structural inspector](wasm.md) allows either arm at each branch. The semantic proof uses two extra facts.

1. If preparation records a fault, publication cannot run the long successful path. If the fault field is clear, preparation must have fallen through.
2. Consider the prefix through the last input, old-state read, clock read or precondition. A return inside it is bounded by the prefix. After that point, the invariant and the completed checks establish the register domain. The verified obligations then rule out a late assertion or arithmetic failure in preparation.

For `m` destinations and a clock flag `c` of 0 or 1, an early fault costs `17 + 3m` to finish. Committing costs `43 + 8c + 4m`. Rejecting a stale result costs `46 + 8c + 3m`. The latter is more expensive for fewer than three destinations and ties at three. Clock continuity uses two destinations in addition to outputs and state cells.

For Level, 120 + 54 gives 174 independent branch steps. From the initialized file, 116 + 52 gives an attainable 168. If an external fault changes the previous average to 2,000, zero input gives a candidate of 1,500. An otherwise impossible postcondition failure now takes all 120 preparation steps. The private page and the history invariant matter.

Every counted opcode has unit weight. The delimiters `else` and `end` cost zero. Count the five exported functions separately. Stack validation, invocation overhead, clock reads, compile time, memory management by the engine, interrupts and bus time require external treatment. The [calling convention](hosts.md#webassembly) uses one serial caller per instance.

## Price a transfer

`clockwing price TASK HOST PUTS GETS BEFORE_NS AFTER_NS [NS_PER_OPCODE]` computes a proposed bound without invoking a prover. Each put writes a byte and each get reads one. Include all actual calls. A sparse transfer assumes unchanged or unused bytes are legitimate. The proof handles repeated addresses. Correct mappings and coherent samples are the host's responsibility.

For Diverter, three byte writes and two reads give 148 operations before the final clock sample, 67 afterwards and 215 in total. A complete copy of both process images costs up to 2,471. Reserve the work of the adapter and execution environment on the correct side of the reading. With hypothetical additional costs of 8,000 and 3,300 ns and a uniform price `p` in ns per counted operation, the checks are

```text
8,000 + 148 p ≤ 44,000
3,300 +  67 p ≤ 10,000
```

The threshold is 100. At 101, the total still fits in 54,000 ns but the publication budget is exceeded by 67 ns. Zero as a threshold means no positive integer price fits. A fixed cost that exceeds its entire allowance is a separate error. The example has no measured target price.

## Host clock rules

The theorem uses conservative whole microseconds at the guest boundary and nanoseconds for the external budget. For elapsed times expressed in nanoseconds, use checked wide arithmetic on the host.

```text
round_up(n) = n / 1000 + (if n % 1000 is zero then 0 else 1)
start_us    = round_up(snapshot_ns - nominal_release_ns)
elapsed_us  = start_us + round_up(gate_ns - snapshot_ns)
age_us      ≥ round_up(oldest_input_age_at_snapshot_ns)
```

Include clock error in the host evidence. Check monotonicity and representability before conversion. With an untrustworthy epoch, a missed job, a clock discontinuity or an unrepresentable value, invalidate the scan or enter a supervised fallback. Never narrow a wrapping timestamp to fit. Rounding two absolute times upward separately and subtracting them loses 998 ns in the example from 1 to 999 ns. Clocked programs also depend on the sampled offsets used for their delay semantics. Any conversion uncertainty relative to physical observations needs its own bound.

If wake-up is within the profile, the measured work on each side stays within the priced bounds and these readings are truthful, handoff meets the deadline. On acceptance the supplied age plus the actual work through handoff respects the freshness limit. An input age plus the full work bound within the limit suffices for a healthy in-domain job to be accepted. A stalled controller cannot ensure its own handoff. See [independent supervision](guard.md).

## Inspect the implementation

- [Mathematical domain](../proofs/Clockwing/Logic.lean), [state induction](../proofs/Clockwing/Invariant.lean) and [call simulation](../proofs/Clockwing/Refinement.lean)
- [Binary encoder](../proofs/Clockwing/Binary.lean), [reader](../proofs/Clockwing/Decode.lean), [normalization proof](../proofs/Clockwing/Normalize.lean) and [file theorem](../proofs/Clockwing/Artifact.lean)
- [Paired count](../proofs/Clockwing/Coupled.lean), [domain prefix](../proofs/Clockwing/Cut.lean), [split maximum](../proofs/Clockwing/Split.lean) and [transfer witness](../proofs/Clockwing/Peak.lean)
- [Clock rounding](../proofs/Clockwing/Admission.lean), [price theorem](../proofs/Clockwing/Price.lean), [full scan theorem](../proofs/Clockwing/Service.lean) and [CLI comparison](../src/delivery.rs)

`lake build` checks the library as individual modules. `python tools/build.py --verify` checks the examples in one batch sharing a common prefix. `python tools/check_delivery.py --full` checks the modular instance, deliberate file and proof changes, a no-witness example and a 256-slot program. The standalone proof includes the entire library. Allow time and memory for the checker on a development machine. A large proof can exceed available resources. For reviewed scripts, `lean -j1 --tstack=65536 Delivery.lean` limits parallel work.

The modeled instruction set is small and independently implemented. The proof does not cover official WebAssembly semantics, general binary validity, correctness of the engine, source parsing, native Rust code generation or a device driver. Use a standard validator and the [independent translation checks](../validation/README.md) as well. A processor-specific timing argument, physical endpoint definition and safety case are still necessary for deployment.

## Specializing a file to one device

[The Rank proof](domain.md#from-a-guest-file-to-five-physical-bits) extends the ordinary `Delivery.lean` with the same program instance used in the domain proof. The corresponding [Lean module](../proofs/Clockwing/Rank.lean) chooses a particular call pattern, extracts all five output bytes from the decoded guest responses and relates them to the intended command and counters. [The application contract](../devices/Ports.lean.inc) independently names the five physical positions. Its conclusion concerns sets of observable histories under specified register assumptions. A real device and the C adapter remain external to the file theorem.
