# Wait for two live samples after reset

[Open the example](https://ox24.github.io/clockwing/editor.html?example=restart) · [Source](restart.cw) · [Tests](restart.cwt) · [Fault trace](loss.cwr)

A zero reading is data. The absence of a previous reading is a different state. This program represents that distinction with `u8?`. It keeps `none(u8)` at startup and after reset. The first valid sample is stored, but a direction is available only after the next valid sample.

`change` returns an optional signed difference. `classify` handles the missing case and classifies a change only when it has a value. `trend` owns the private instance through `step`. Both `change` and `trend` declare `history 1`. The pure classifier declares `history 0`. This is a separate single-entry program with its own deadline, independent of the [three-node deployment](../trend).

Run at the repository root.

```sh
clockwing test projects/restart/restart.cw projects/restart/restart.cwt
clockwing verify projects/restart/restart.cw
clockwing verify projects/restart/restart.cw profiles/local.host
clockwing simulate projects/restart/restart.cw profiles/local.host projects/restart/loss.cwr
```

| Call | Status | Value | Reason |
|---:|---|---|---|
| 1 | Ok | Unknown | First byte is zero |
| 2 | Ok | Rising | Change from 0 to 255 |
| 3 | Sequence | Unknown | Wrong generation, reset requested |
| 4 | Ok | Unknown | Store 19 as the first live byte |
| 5 | Ok | Rising | Change from 19 to 215 |
| 6 | Late | Unknown | The publication check detects an overrun |
| 7 | Ok | Unknown | First valid zero after the reset |
| 8 | Ok | Stable | A second zero is a valid observation |

The compiled function takes 96 instructions. The example host gives a 222 µs response bound under its assumptions. The entry deadline is 250 µs. The sixth call injects a completion check at 241 µs with a 10 µs commit allowance, deliberately outside that model. Detecting the violation does not make the late result timely.

The contract of `classify` proves exactly when a result is unknown. Its numerical thresholds are exercised by tests. [The related trend project](../trend) provides an independent specification of the threshold rule for the separate classifier that always receives a signed difference.
