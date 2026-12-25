# Two measurements from a signed sample block

[Open all three files in the editor](https://ox24.github.io/clockwing/editor.html?example=features&panel=functions) · [Scope rules](../../docs/functions.md#publish-a-module) · [Proof of the exact result](Specification.lean.inc)

Given a block of signed bytes, compute the largest absolute value and the sum of absolute changes between consecutive values. Both operations accept two, three or four samples. Only the three-sample client has a deployment in this project.

- [Peak](peak.cw) maps each sample to its absolute value. Its maximum must bound every magnitude and equal one of them.
- [Travel](travel.cw) shifts each sample by 128 before taking differences. The shift cancels. Its contract states the sum in the original coordinates.
- [The client](main.cw) imports both `measure` functions under local names. Each module has its own private `normalize`. The [manifest](app.cwp) keeps compilation order explicit.

## Run and inspect

Run these commands at the root of a kit, with `clockwing` on the path. Use simulated inputs only. Read the [research preview notice](../../README.md#clockwing) first.

```sh
clockwing inspect projects/features/app.cwp
clockwing eval projects/features/app.cwp 'summarize[3]([3, -2, 4])'
clockwing trace projects/features/app.cwp 'summarize[3]([3, -2, 4])'
clockwing test projects/features/app.cwp projects/features/features.cwt
clockwing test projects/features/app.cwp projects/features/plateau.cwt
clockwing simulate projects/features/app.cwp profiles/local.host projects/features/calls.cwr
```

The first block gives `Features { peak: 4, travel: 11 }`. The two distances are 5 and 6. The editor combines the [nine original checks](features.cwt) with a [regression test](plateau.cwt). The function list has nine callable specializations. The two private definitions appear in traces and proof reports. `Peak.normalize(-3)` is an invalid external call.

## Check the claims separately

```sh
clockwing verify projects/features/app.cwp
python tools/review_library.py projects/features/app.cwp
clockwing verify projects/features/app.cwp profiles/local.host --emit feature-build
python tools/review.py projects/features/app.cwp profiles/local.host feature-build/program.wasm
python tools/test_modules.py --kit
```

The first pair checks the contracts of all eleven definitions and specializations. The second pair checks the selected entry against the original project, profile and delivered WebAssembly. A private rename can leave the binary unchanged while invalidating a saved proof about the old files. The final command runs the independent requirement and mutation checks. Omit `--kit` in a checkout after building the release compiler.

The profile assumes 10 µs of jitter, 10 µs fixed work, 2 µs per instruction and 10 µs for commit. To change the entry, edit only the size argument on the last line of `main.cw`.

| Samples | Instructions | Response bound | 200 µs deadline |
|---:|---:|---:|---|
| 2 | 55 | 140 µs | Admitted |
| 3 | 83 | 196 µs | Admitted |
| 4 | 111 | 252 µs | Rejected |

At each size, a deadline exactly equal to the bound is admitted. A deadline one microsecond shorter is rejected. This is a conditional calculation for [local.host](../../profiles/local.host). It supplies no measurements or hardware guarantees.

## Test a weaker specification

The client only promises upper bounds on its two fields. A mistaken optimization might report zero total movement whenever the first two samples are equal. The [test driver](../../tools/test_modules.py) makes that change in a temporary directory. It passes the original nine checks. The extra test uses `[1, 1, 2]`, where the correct answer is 1 and the altered program reports 0. Its response bound also rises to 204 µs.

The [separate specification](Specification.lean.inc) defines the peak and total variation mathematically. It checks the input domain and every return and state write against the actual source for each size. The [negative theorem](Mutant.lean.inc) establishes that the altered source satisfies its written contracts while violating the stronger requirement. The computation and its deadline are independent claims.
