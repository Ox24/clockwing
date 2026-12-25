# Typed folds

[Language guide](../../docs/folds.md) · [Try the first minimum](https://ox24.github.io/clockwing/editor.html?example=cheapest&panel=tests) · [Compare with loops](../../research/results/folds.json)

| Program | Question | Contract |
|---|---|---|
| [decimal.cw](decimal.cw) | Does the order matter? | Recover the four input digits from the output. |
| [cheapest.cw](cheapest.cw) | Can an update carry several fields? | Return the first minimum and its position, or no value for an empty prefix. |
| [advance.cw](advance.cw) | What happens at the expansion limit? | Return the input plus 128. |

From the kit root with the CLI on your path, run the examples against simulated inputs.

```sh
clockwing trace projects/fold/decimal.cw 'decimal([1,0,9,3])'
clockwing test projects/fold/cheapest.cw projects/fold/cheapest.cwt
clockwing check projects/fold/advance.cw profiles/local.host
python tools/test_folds.py --kit --full
```

[Meaning.lean.inc](Meaning.lean.inc) proves the decimal and increment results from the source bytes. The [driver](../../tools/test_folds.py) also weakens the comparison in a temporary copy and checks [tie.cwt](tie.cwt) as a counterexample. A hard deadline in these examples is conditional on the supplied costs and reservation assumptions.
