# Checking a library in more than one project

[Compare the source files](https://ox24.github.io/clockwing/proofs.html) · [Run the examples](../projects/wire) · [Proof of transfer](../proofs/Reuse.lean) · [Independent reviewer](../tools/review_group.py)

Two programs may need the same library even when their data, timing and execution environments differ. Clockwing can check up to eight documents together. A document is one `.cw` source file or one ordered `.cwp` project. The kernel checks the entire group in a new Lean session. The compiler does not load a saved environment from a previous build.

## Verify the programs

The [Wire module](../projects/wire/wire.cw) decodes little-endian 16-bit integers. The [first project](../projects/wire/pixel.cwp) converts three 16-bit color channels into an RGB565 pixel. The [second](../projects/wire/elapsed.cwp) takes the difference of two readings of a wrapping counter.

```sh
clockwing verify projects/wire/pixel.cwp --with projects/wire/elapsed.cwp --plan
clockwing verify projects/wire/pixel.cwp --with projects/wire/elapsed.cwp
clockwing verify projects/wire/pixel.cwp --with projects/wire/elapsed.cwp --fresh
```

The first command prints a proposal. It does not check the assertions. The other two commands prove every definition. The last disables reuse so you can compare the same sources and proof prelude.

| Definition | Operations when checked alone | Display project | Counter project |
|---|---:|---|---|
| `Wire.word` | 10 | Fresh | Reuse |
| `Wire.words[1]` | 15 | Fresh | Reuse |
| `Wire.words[2]` | 29 | Fresh | Reuse |
| `Wire.words[3]` | 43 | Fresh | Reuse |
| `pixel` | 52 | Fresh entry | Absent |
| `elapsed` | 38 | Absent | Fresh entry |

There are ten definition occurrences. Six need new proofs. Reuse saves four initial-state searches and four safety checks, including one for a size the counter never calls. Both entries still expand their callees. Adding the operation counts in a column would double count work at runtime.

`shared fn` has a different purpose. It lets the compiler [remove repeated calculations](sharing.md) inside a single program. Grouping proofs leaves the register program, input layout and binary unchanged.

## When a proof can be used again

1. Read the ordered project files and resolve modules, imports, types, constants, sizes and contracts. Every private, public and unused definition is in scope for verification.
2. Compare the lexical tokens of the new source with those of each earlier source. Comments and spacing can change. Stop at a complete top-level declaration before the first differing token. A module closes as a unit, including its private definitions and exports.
3. Within that prefix consider matching concrete definitions at the same positions. Exclude both entry points. Choose the earlier document supplying the most candidates, breaking ties in favor of the first. Without a usable source each definition receives the ordinary check.
4. Lean reconstructs each project independently. A transfer requires a proved donor and equal **complete images** at the nominated positions. The image includes the header, port and state layouts, initialization and the ordered program, including its checks. The matching token prefix must parse on its own and contain exactly the claimed number of concrete definitions.
5. Check every remaining definition. This includes fresh evidence that some admissible initial input exists. An empty domain cannot justify an implementation. The result also supplies the existing history, invariant and register-assignment theorems for each project.

The prefix rule is conservative. Changing an unrelated constant before the module may force new work for every definition. Changing an import after the module leaves the earlier module eligible. Changing the entry deadline by itself leaves helper proofs eligible. An invalid submitted assignment is refused. Generate a new plan or run `--fresh`.

### Why the rule is sound

Write `U(d)` for the nonempty list of images that Lean derives from the bytes of a document `d`. The single-document property `Checked d` says every member satisfies `Sound`. If an earlier document `a` is checked and `U(a)[k] = U(d)[k]`, substitution gives `Sound` for the recipient image. This is [`ClockwingReuse.transfer`](../proofs/Reuse.lean). Equality of output samples or Wasm files alone is insufficient to identify a declaration.

The independent reader proves [`ClockwingReview.Group.checked`](../proofs/GroupReview.lean) by induction over the documents. A coverage lemma puts every image in the fresh work list or at an assigned position. Each edge points into the already checked prefix. An assignment cannot justify itself or form a cycle. The theorem covers the selected positions. It does not assert that the compiler chose the largest possible set.

### The two kinds of evidence

```sh
clockwing verify projects/wire/pixel.cwp --with projects/wire/elapsed.cwp --plan > plan.tsv
python tools/review_group.py plan.tsv projects/wire/pixel.cwp projects/wire/elapsed.cwp --json
clockwing verify projects/wire/pixel.cwp --with projects/wire/elapsed.cwp --lean > pair.lean
clockwing verify projects/wire/pixel.cwp --with projects/wire/elapsed.cwp --check pair.lean
```

Use a shell that preserves UTF-8 output without a byte-order mark. Older Windows PowerShell may transcode redirected native output. The [browser export](https://ox24.github.io/clockwing/proofs.html#plan) contains the plan as plain ASCII.

- **Assignment.** The independent checker accepts the table and the source files as data. It runs a [fixed proof](../tools/ReviewGroup.lean) from the trusted kit, with no Clockwing binary, solver or producer-supplied Lean script. It checks project assembly, the assignments and all remaining obligations. A table can remain applicable to another source after a comment edit. A successful review concerns the supplied bytes. Keep the report with its file digests.
- **Generated proof.** `--lean` emits a proposal. `--check` regenerates the proof from the original documents, checks it against the supplied file, then passes the regenerated text to Lean. The text includes the checker version, mode and original bytes. Even a changed comment requires regeneration. Use the same tool versions for this check.
- **Failure.** A malformed plan, an inadmissible witness, a failed proof tactic or an exhausted resource limit leaves a claim unverified. A concrete failing input is stronger evidence. Only a reproduced counterexample establishes a violation.

For functions where the nearest inputs to zero violate `requires`, give the fixed reader a flattened admissible example, such as `--initial '1:decode=2,7'`. The prefix is the one-based document number. A transferred definition gets its witness from its earlier proof. The checker refuses extra examples for transferred definitions.

### Format and limits

Use `clockwing verify A --with B [--with C ...] [--fresh] [--plan | --lean | --check FILE]`. The group must contain two to eight documents. The normal [per-program limits](functions.md#limits-of-this-implementation) still apply. The browser has a separate 256 KiB input buffer. Resource limits may prevent a proof from finishing.

The tab-separated header records `clockwing-plan`, format `1`, the exact checker version, mode `reuse` or `fresh` and the document count. Document numbers start at one and member positions start at zero. Each row gives the document, member, name, operation count, persistent cell count, decision, earlier document, prefix length in tokens and concrete definition count in that prefix. An entry row always requires a fresh proof. A fresh row has zeroes in all three reference fields. The [negative tests](../tools/CheckReuse.lean) include a wrong prefix, a substituted expansion, a self-reference and an omitted member.

## Verify a deployment separately

```sh
clockwing verify projects/wire/pixel.cwp profiles/local.host --emit display
python tools/review.py projects/wire/pixel.cwp profiles/local.host display/program.wasm
clockwing verify projects/wire/elapsed.cwp profiles/local.host --emit counter
python tools/review.py projects/wire/elapsed.cwp profiles/local.host counter/program.wasm
```

Under the [illustrative host prices](../profiles/local.host) each invocation takes at most `30 + 2n` µs for `n` retained instructions, including jitter and handoff. Each uses 1,280 bytes of workspace in one 64 KiB Wasm page. Host memory, preemption, runtime overhead and physical I/O must be covered independently.

| Entry | Activation | Response | Deadline | Guest bytes | Maximum guest opcodes before / after / jointly |
|---|---|---:|---:|---:|---|
| `pixel` | Every 500 µs | 134 µs | 150 µs | 3,422 | 590 / 49 / 639 |
| `elapsed` | Sporadic, minimum interval 2 ms | 106 µs | 120 µs | 2,561 | 379 / 49 / 428 |

The bound includes the fallback path. The model accepts equality and refuses deadlines of 133 µs and 105 µs respectively. Opcode counts are a separate quantity from the register instruction count used by this profile. These tests require no real-time kernel and establish no physical execution-time bound.

### Three changes worth testing

| Change in the second project | New proofs for the pair | Functional check | Modeled timing |
|---|---:|---|---|
| [Insert a comment](https://ox24.github.io/clockwing/proofs.html?change=comment#plan) | 6 | Same definitions | 106 µs ≤ 120 µs |
| [Check the low byte](https://ox24.github.io/clockwing/proofs.html?change=contract#plan) | 10 | Every decoded word has the required low byte | 142 µs > 120 µs |
| [Exclude 65,535](https://ox24.github.io/clockwing/proofs.html?change=invalid#plan) | 10 requested | Bytes 255 and 255 refute the new clause | 118 µs ≤ 120 µs |

The second change adds an executable postcondition. It increases the entry from 38 to 56 instructions even though it states a true property. The last row meets the arithmetic deadline test and fails functional verification. Neither check can stand in for the other.

## Evaluation and limitations

Across [512 edit combinations](../research/results/reuse.json), the compiler assigned 120 of 896 equal ordinary images to earlier proofs. The other 776 required fresh checks under the prefix rule. In 12 cases identical guest bytes did not yield any reusable definition. In 28 cases a changed binary retained at least one reusable proof. The [study](../research/reuse.mjs) compares the native and browser compilers, a separate Lean evaluator and 131,072 guest calls. It checks proposal decisions and generated code for this finite set. The general transfer theorem is a separate kernel result.

The [paired trials](../research/results/group-trials.json) from version 0.8.8 compare the same two source projects with reuse on and off. The amount of proof work changes. Parsing both sources and checking both entries remain necessary. Elapsed times include tool startup and machine load. They describe verification on one host and cannot be used to set a program deadline.

The [current accounting](../research/results/group-work.json) records the generated proof sizes for this version. Adding a grammar rule can enlarge the shared prelude without changing the assignment. The historical wall times stay with the exact source digests and sizes used for the measurement.

Run the following from the kit. Use a fresh output filename for a new measurement.

```sh
python tools/test_group.py --kit --full
node research/reuse.mjs --kit --check
python research/groups.py --kit --check
python research/groups.py --kit --measure my-trials.json
```

See [research methods](../research/README.md), the [trust boundary](verification.md#trust-boundary) and the [roadmap](roadmap.md).
