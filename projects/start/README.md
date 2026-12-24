# Start a Clockwing project

This project has one function, its tests and an optional timed entry. Run these commands from this directory with `clockwing` on your path.

## Develop the function

Open `main.cw`. For any two signed 16-bit integers, `distance` returns their absolute difference. Its result has to represent 65,535, the distance between −32,768 and 32,767. The three postconditions specify the answer without repeating the call to `abs`.

```sh
clockwing check main.cw
clockwing eval main.cw 'distance(-5, 3)'
clockwing trace main.cw 'distance(-5, 3)'
clockwing test main.cw main.cwt
clockwing contract main.cw --call 'distance(-5, 3)' --candidate 9
```

The function returns 8. The first two inequalities allow 9, but the third clause excludes it. Try removing just the third clause and run the five tests and the candidate check again. The tests still pass. The weaker specification now admits 9. Restore the clause before asking for a unique result.

To adapt this project, replace the function and the tests. The function can also call earlier helpers. Add their source files to `app.cwp` before their callers.

## Check the timed entry

`app.cwp` loads `main.cw` and then `entry.cw`. The latter binds a single invocation to a deadline and a fallback. The host profile is a hypothetical set of upper bounds. The call script exercises the entry in virtual time.

```sh
clockwing inspect app.cwp
clockwing check app.cwp example.host
clockwing simulate app.cwp example.host calls.cwr
```

The original program has 20 operations. With the example costs the response bound is 70 µs. A deadline of 70 µs passes. A deadline of 69 µs fails. Update the entry, fallback, calls and profile when you change the program.

## Verify the claims

With Lean 4.19 and Z3 on your path, verify the function, check whether the entry contract determines the result, then check the source, host assumptions and emitted WebAssembly together.

```sh
clockwing verify main.cw
clockwing contract app.cwp --require-unique
clockwing verify app.cwp example.host --emit evidence
```

The last command needs a new directory. It records the project and the guest that were checked. See the [language guide](https://github.com/Ox24/clockwing/blob/main/docs/functions.md) for proof scope and independent review.

## Research preview

Run in isolation with simulated inputs. No costs in this example establish a hardware deadline. Zero is also a valid normal output, so the caller must read the fault status before interpreting the result. No assurance of a safe fallback is implied.
