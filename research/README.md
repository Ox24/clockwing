# Reproducing the Clockwing experiments

The primary question is how often a local deadline check misses a communication constraint in a specified synthetic design, and which of those conflicts a phase change can resolve. A separate engineering test compares generated implementations. No field measurements, human subjects or private datasets enter the grid.

## Environment

The reference run used Rust 1.90.0, Lean 4.19.0, Z3 4.15.3, Python 3.12 and Node 24 on Windows x86-64. The Rust workspace has no third-party crates. Install Rust's `wasm32-unknown-unknown` target, make `lean` and `z3` available on PATH, then run at the repository root with Python assertions enabled.

```sh
cargo test --workspace --locked
cargo clippy --workspace --all-targets -- -D warnings
lean proofs/Rules.lean
python tools/build.py --verify
python research/study.py
git diff --exit-code -- research/results site/examples.json
```

The build script uses ordinary executables. No driver, real-time privileges or network service is required after toolchain installation. It writes generated artifacts to `dist` and an editor compiler to `site/compiler.wasm`. The source of all profiles and traces is in this repo. Use UTF-8. Binaries may differ across platforms.

## Timing design

The compiled diverter costs 17 instructions. Freeze that program, its 180 µs deadline, phase 180 µs, 10 µs fixed work, 10 µs publication, eye epoch 0 and delivery interval [42,100], and axis minimum delay 65. Cross these factors exactly once in the stated order.

| Factor | Values |
|---|---|
| Period | 250, 1000 |
| Maximum age | 240, 360, 420, 1200 |
| Dispatch jitter | 0, 20, 60, 120 |
| Time per instruction | 1, 2, 4, 8 |
| Axis epoch | −160, −80, −40, 0, 40 |
| Axis latest delivery | 100, 160, 220, 280 |
| Clock error radius | 0, 15, 40 |

[grid.rs](../examples/grid.rs) evaluates the Rust analyzer. [study.py](study.py) independently enumerates every possible integer phase, evaluates event inequalities at their adverse endpoints and checks the admission flags, phase band, first maximizer, margin and instruction ceiling. It also checks factorial coverage and regenerates the line simulation. [A smaller Rust test](../tests/timing.rs) enumerates intermediate event times and equality cases. The Python oracle shares the stated event model. Agreement cannot establish that the model describes a given plant.

| Outcome | Configurations |
|---|---:|
| Full factorial design | 7,680 |
| Local response within deadline | 6,240 |
| All conditions at the configured phase | 1,561 |
| All conditions at some phase | 2,962 |
| Recovered by phase change | 1,401 |
| Local pass with no usable phase | 3,278 |

The grid weights its factors uniformly by design. Counts describe the chosen levels. They are neither field failure rates nor samples drawn from a plant population. No inferential test is applied.

[Full grid](results/grid.csv) · [Factor summaries and grid digest](results/summary.json) · [Two-source simulation](results/line.csv)

## Differential execution

The [independent JavaScript oracle](../tools/differential.mjs) implements the intended equations for five tasks. Seed `0x4517f00d` drives a fixed linear congruential generator. Each task receives 10,000 sequential rows including generation wrap, stale reads, invalid status, out-of-range values and deadline boundary cases. Compare the fault number and every output byte with a separately built Rust target and an import-free, fixed-memory Wasm target. Later scans can expose divergent persistent state. Internal state is not compared byte for byte. The two targets share the Rust kernel and are not independent compilers.

The same test compares the native and WebAssembly development tools' reports, proof files, listings, replay and generated code for each example. [Result counts](results/differential.json) record only completed runs. The script aborts on a mismatch. The test corpus is a regression test rather than a proof of semantic equivalence.
