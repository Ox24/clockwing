# Pulse detection and sliding windows

[Open the detector](https://ox24.github.io/clockwing/editor.html?example=pulse&panel=ir) · [Language and proof guide](../../docs/sharing.md)

`pulse.cw` uses two functions in a module to compute energy and peak power from the same four complex samples. Each input component is a signed byte. The result flags a sample that accounts for more than half of the frame energy. The equality case matters. Two equal peaks with the rest of the samples zero give a false flag.

From the kit root, run the seven tests and the script, then verify the program and submit its guest to the independent checker.

```sh
./clockwing test projects/pulse/pulse.cw projects/pulse/pulse.cwt
./clockwing simulate projects/pulse/pulse.cw profiles/local.host projects/pulse/pulse.cwr
./clockwing verify projects/pulse/pulse.cw
./clockwing verify projects/pulse/pulse.cw profiles/local.host --emit pulse-proof
python tools/review.py projects/pulse/pulse.cw profiles/local.host pulse-proof/program.wasm
```

[Meaning.lean.inc](Meaning.lean.inc) specifies the ordered writes at byte offsets 0, 4 and 8. It proves more than the source postcondition. It derives both numeric fields from every legal combination of signed components and proves when the flag identifies a unique sample. Run `python tools/test_sharing.py --kit Sharing.test_application` to check it.

[windows.cw](windows.cw) returns eight sums over overlapping windows. Use `./clockwing ir projects/pulse/windows.cw --slots` to see how 542 requests map to 248 instructions. The [tests](windows.cwt) include full-scale components, an isolated pulse and a ramp.

Both deadlines are tight under the hypothetical profile. The example uses simulated inputs and supplies no hardware timing guarantee.
