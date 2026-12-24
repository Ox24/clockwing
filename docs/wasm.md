# Compiling and checking a WebAssembly controller

The easiest experiment is in the [workbench](https://ox24.github.io/clockwing/lab.html). Edit a program, its host profile and a trace. Use **Check timing**. Choose **Controller · WebAssembly** and download `direct.wasm`. Choose **Wasm path bound · Lean** and download `Module.lean` without changing the program or profile between downloads.

With the native CLI, the following commands produce the same bytes and check the same certificate. Use a new filename. The CLI refuses to overwrite a file. The inspector uses Node 20+ and the proof uses Lean 4.19.0.

```sh
cargo run -- wasm examples/diverter.cw profiles/pac.host direct.wasm
node tools/inspect_wasm.mjs direct.wasm
node tools/inspect_wasm.mjs direct.wasm --lean > Module.lean
node tools/inspect_wasm.mjs direct.wasm --check Module.lean
```

Use UTF-8 redirection, for example Bash or PowerShell 7. The last command reconstructs the certificate from the supplied bytes, compares the full certificate text and runs Lean on the regenerated text. To check a browser download use the last command directly. A certificate for a different file is rejected. Run `clockwing verify TASK HOST` as well for the source contract, logical controller image and timing checks.

To check the data and the actual transaction cost together, use [`clockwing refine`](refinement.md). It checks a stronger claim about the same direct file with a separate proof called `Delivery.lean`.

## Three modules with different roles

| File | How it is made | Runtime memory | Intended use |
|---|---|---|---|
| `compiler.wasm` | Rust front end compiled to Wasm | Allocates | Editor, compiler and simulator outside the cyclic thread |
| `task.wasm` | Standalone Rust task compiled by rustc | Two fixed 64 KiB pages | Reference implementation shared with native code |
| `direct.wasm` | [Direct backend](../src/wasm.rs) builds a Wasm binary | One fixed private 64 KiB page | Straight-line target with inspectable control paths |

The two controllers have no imports and use the same [calling convention](hosts.md#webassembly). Use one host thread and a new instance for a new task. Keep the instance alive between scans. Initialize, compile, validate, allocate and warm the engine before the periodic work starts. A JavaScript host is convenient for testing. It has no established delay bound here.

## Run two scans

Save this as `sample.mjs` beside the downloaded diverter module and run `node sample.mjs`.

```js
import {readFileSync} from "node:fs";
const bytes = readFileSync("direct.wasm");
const {instance} = await WebAssembly.instantiate(bytes, {});
const w = instance.exports;
for (let cycle = 1; cycle <= 2; cycle++) {
  // Detected, ready and clear. The other input bytes are unused here.
  w.put(0, 1);
  w.put(1, 1);
  w.put(2, 0);
  const started = w.begin(cycle, cycle, 1, 240, 5);
  if (started !== 0) throw Error("scan already pending");
  const fault = w.finish(48);
  console.log(cycle, fault, w.get(0), w.get(1));
}
```

Expect `1 0 0 1` followed by `2 0 1 0`. Each row gives the cycle, fault, divert and inhibit. These are logical bytes. For a packed command image see [process-image replay](captures.md).

## What the proof measures

The [independent inspector](../site/inspector.js) parses the finished binary, checks the fixed module structure and accepts a limited set of integer operations, memory loads and stores, locals, selects, forward conditionals and returns. The implementation uses the [WebAssembly binary format](https://webassembly.github.io/spec/core/binary/modules.html) and its [instruction encodings](https://webassembly.github.io/spec/core/binary/instructions.html). Engine validation checks the types and operand stack.

[Lean](../proofs/Wasm.lean) checks that the reconstructed syntax uses the allowed subset. It serializes the function bodies, local declarations, module header, signatures, exports, memory and data back to bytes. `Artifact.exact_bytes` proves those bytes equal the literal list in the certificate. That is why the checker also compares the file on disk with the certificate.

The control tree drops values. Both arms of an `if` are possible. Ordinary instructions cost one, including `if` and `return`. The `else` and `end` delimiters cost zero. Each subtree has two exit bounds. For a sequence AB, the fallthrough bound is the sum of the fallthrough bounds. The early-return bound is the larger of returning from A and falling through A before returning from B. Impossible exits have no cost candidate. The induction in `ClockwingWasm.bound` applies to every path in this model. Branch correlations can make the bound conservative.

The [released results](../research/results/wasm.json) for the diverter give these upper counts.

| Entry point | Count per call | Calls in one full transfer |
|---|---:|---:|
| `put` | 12 | 128 |
| `begin` | 116 | 1 |
| `finish` | 58 | 1 |
| `get` | 6 | 128 |
| `word` | 9 | 0 |

This structural analysis gives 174 counted operations per pair, 2,478 with both complete images or 222 with three input bytes and two output bytes. The inspector reads the module without running its code. In the direct backend the inspected CWV1 table is a copy. The executable instructions are emitted separately from the same IR.

## Data semantics

The [refinement certificate](refinement.md) uses actual instruction semantics. For the initialized diverter, the two attainable maxima are **112 and 55**. A stale input cannot choose the successful store path. A late assertion failure would contradict the scan contract on a state that the guest can reach. This gives **167** per pair, **2,471** with both full images and **215** with just the declared fields. A separate witness checks that these values can be attained.

The [supplementary translation validator](../validation/README.md) checks the direct module against a separately generated CWV1 reference. It models the stack, memory, accessors, fault codes, integer arithmetic and both transaction calls in Z3. It detects a one-byte deadline edit even when the path counts and embedded table are unchanged. The [history theorem](../proofs/Trace.lean) proves conditional composition of individual call obligations. [The lowering proof](../proofs/Clockwing/Refinement.lean) discharges these hypotheses directly without importing any solver verdict.

## Converting counts to a deployment constraint

Let `p` and `g` denote the number of input and output byte calls. If a target analysis establishes an upper price `L` nanoseconds per counted operation for this particular module and engine, then the following tests can be used for the example after checking the stronger certificate. All uncounted work needs a separate bound. Charge each expense exactly once.

```text
before_gate_ns + (12p + 112) L ≤ 44,000
after_gate_ns  + (55 + 6g) L ≤ 10,000
wake_delay_ns                 ≤ 20,000
```

The first line covers the assumed fixed cost plus 17 IR slots. The second covers the tail. Host calls, engine transitions, delimiter handling, time reads, interference, scheduling, adapter work, coherent publication and any physical endpoint must be included in the applicable bounds. A different module changes the counts. A different processor or engine can change the price. The supplied profile has **no established price** for either Wasm backend.

The direct file is checked in both directions in the Lean model. The generic lowerer, parser, interpreter and kernel definitions need review. A formal connection to the official WebAssembly semantics remains open. Engine and host correctness remain assumptions. The differential tests compare actual executions. Engine traps, an unresponsive thread or failure to publish must be handled independently.
