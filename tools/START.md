# Clockwing 0.2.0

Extract this directory first. Open **workbench/index.html** to explore the timing model, or open **workbench/lab.html** to edit and run a controller. The compiler runs locally. No server, network connection or special kernel is needed. The links to GitHub require a connection.

For the first experiment select the diverter, run its trace, then explore its states. The output changes only after two good scans. Cycle 2 has a repeated sequence number. It resets the state and requests the fallback. Replace the last assertion with `assert !open` and explore again to see the shortest failing trace.

Open **workbench/route.html** for the three-controller experiment. Choose the tighter history limit, move both start times and try losing probe sample 12. The reference proof in `networks/generated/Route.lean` covers the unmodified schedule. The four-page [technical note](workbench/clockwing-routes.pdf) derives the exact count of phase pairs for any history budget.

## Command-line kits

The Windows and Linux kits include an executable. In PowerShell, use `.\clockwing.exe` where the following commands show `./clockwing`. Run from the extracted directory.

```sh
./clockwing --version
./clockwing route networks/cooling.route
./clockwing route networks/cooling.route --replay networks/temperatures.trace
./clockwing check examples/diverter.cw profiles/pac.host
./clockwing prove examples/diverter.cw
./clockwing run examples/diverter.cw profiles/pac.host traces/diverter.trace
./clockwing bus examples/diverter.cw profiles/pac.host traces/diverter.bus
./clockwing place examples/diverter.cw profiles/pac.host examples/thermal.cw profiles/thermal-slot.host examples/level.cw profiles/level-slot.host
```

You should see a 74 µs response bound, 16 transitions, a replay with several rejected scans, a capture with hexadecimal command bytes and a 41-instruction ceiling with two fixed neighbours. The following audit is expected to **fail**. It finds observations that contradict the sample profile.

```sh
./clockwing audit examples/diverter.cw profiles/pac.host research/results/desktop/run3.csv
```

## Recheck the evidence

All three kits include sources, example host profiles, traces and generated targets. See `generated/diverter/` for the listing, Rust and WebAssembly controllers, expected results and proof files. The distributed case uses `pac.host`. The four local tasks use `local.host`.

Install Lean 4.19.0 and Z3 4.15.3 separately to check the proofs. Use Node 20+ to compare the direct module with its certificate. No local solver is required to run the finite explorer. From any kit run the first six commands. The CLI kits also support the last two commands to regenerate and check scan and timing obligations from source.

```sh
lean generated/diverter/Scan.lean
lean generated/diverter/Timing.lean
lean networks/generated/Route.lean
lean proofs/Cooling.lean
z3 generated/diverter/scan.smt2
node tools/inspect_wasm.mjs generated/diverter/direct.wasm --check generated/diverter/Module.lean
./clockwing verify examples/diverter.cw profiles/pac.host
./clockwing route networks/cooling.route --verify
```

Expect Lean to list the theorems and their logical dependencies. Z3 should report `sat` then `unsat`. See `docs/verification.md` and `docs/object.md`. The exact source revision and full reproduction scripts are available at the URL in `SOURCE.txt`. The [first paper](workbench/clockwing.pdf) covers the single-consumer timing study. Both papers have BibTeX entries in `workbench/`.

## Optional data check

With Python 3.10+ and the pinned dependencies in `validation/README.md`, run `python validation/check.py --compare research/results/validation.json` to check the five individual direct modules. Run `python validation/check.py --network --compare research/results/route-validation.json` for the three connected ones. Use a fresh reference from a trusted source build for independent review. The full mutation tests need the repository and a release build.

## Limits

These are research tools for offline experiments. The timing and memory checks are conditional. The host, external clocks, drivers, deployment stack and physical outputs need separate validation. A timely fallback cannot be guaranteed by a stalled task. Never connect this preview to live equipment.
