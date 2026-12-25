# State invariants in Clockwing

[Guide](../../docs/invariants.md) · [Switch buffers](https://ox24.github.io/clockwing/invariants.html) · [Edit the rolling sum](https://ox24.github.io/clockwing/editor.html?example=rolling)

Use an isolated test environment with simulated I/O. Run the commands from the kit root and put the native compiler on your path.

```sh
clockwing inspect projects/rolling/rolling.cw
clockwing test projects/rolling/rolling.cw projects/rolling/rolling.cwt
clockwing trace projects/rolling/rolling.cw 'rolling[3](17)' 'rolling[3](255)'
clockwing simulate projects/rolling/rolling.cw profiles/local.host projects/rolling/rolling.cwr
clockwing verify projects/rolling/rolling.cw
python tools/review_library.py projects/rolling/rolling.cw
clockwing verify projects/rolling/rolling.cw profiles/local.host --emit checked
python tools/review.py projects/rolling/rolling.cw profiles/local.host checked/program.wasm
```

The first three results are 17, 272 and 282. The third arrives exactly at the hypothetical deadline. A deliberately late fourth call returns the fallback and resets the buffer, so the next byte produces 23. A sequence error then forces a second reset. The following zero is a normal result with status `Ok`.

[Behavior.lean.inc](Behavior.lean.inc) specifies the mathematical sum independently of the cached value and proves the result on arbitrary finite byte sequences. Run `python tools/test_invariants.py` from the source checkout or add `--kit` in a native kit. The tests also change the seeds, eviction rule, deadline and guest bytes.

Two smaller programs isolate the proof rule. [rails.cw](rails.cw) adds a missing relationship to [an older example](../window/rails.cw). [page.cw](page.cw) switches between two active pages while reserving a third. Change the final `else { 0 }` to `else { 2 }` and two consecutive switches break the invariant. Try the [failing variant](https://ox24.github.io/clockwing/invariants.html?version=wrong) to export the case and replay it.
