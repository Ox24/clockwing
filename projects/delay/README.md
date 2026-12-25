# A delay line with a checked history bound

[Edit and run the program](https://ox24.github.io/clockwing/editor.html?example=delay&panel=functions) · [Source](delay.cw) · [Tests](delay.cwt) · [History semantics](../../docs/history.md)

`delay[N]` holds N bytes. It returns the oldest one and shifts a new byte into the first position. All cells start at zero. The first N calls after startup or reset return zero.

The function declares `history N` and gives a postcondition for the returned byte and every updated cell. The compiler checks the declaration separately for lengths 1 through 8. The only deployed entry in this file uses three bytes.

Run from the repository root with a trusted compiler on the path.

```sh
clockwing eval projects/delay/delay.cw "delay[3](12)" "delay[3](27)" "delay[3](43)" "delay[3](55)" "delay[3](16)"
clockwing test projects/delay/delay.cw projects/delay/delay.cwt
clockwing verify projects/delay/delay.cw
python tools/review_library.py projects/delay/delay.cw
clockwing check projects/delay/delay.cw profiles/local.host
```

The five calls return 0, 0, 0, 12 and 27. The three-byte entry uses 23 instructions. The example profile gives a local response bound of 76 µs, including jitter. A deadline of 76 µs passes. A deadline of 75 µs fails. These figures come from the supplied model.

Try declaring `history N - 1`. Checking all definitions fails at `delay[1]`. Checking the deployed entry fails at `delay[3]`. Removing the clause entirely drops a claim. It leaves the generated WebAssembly unchanged for all eight lengths. [The independent tests](../../tools/test_retention.py) check both boundaries.
