# Writing a Clockwing task

A task maps one snapshot of inputs and old state to a candidate output image and next state. The host chooses when to call it. Every declaration and statement occupies one line. Blank lines and `#` comments are ignored. Time uses whole microseconds.

## Start with a filter

```text
task Level period 500 deadline 100 fresh 100
input raw : int[0, 1000] at 0
state avg : int[0, 1000] = 0
output filtered : int[0, 1000] at 0 fallback 0
let value = (3 * avg + raw) / 4
next avg = value
write filtered = value
ensures result(filtered) <= 1000
```

Every 500 µs the filter expects a sample. Its output must be handed off within 100 µs of the nominal release. The sample used by this invocation must be at most 100 µs old at handoff. The state intentionally contains history. The freshness contract covers the current snapshot only.

For three input samples of 1000 the stored averages become 250, 437 and 577. Division truncates toward zero. The front end bounds the numerator by 4000, then bounds the result by 1000. Change the divisor to 3 and the next state can escape its type. Put a 1001 in a trace and the runtime returns the fallback and resets the state.

## Grammar

```text
program    = header newline [ "clock" "jitter" nat newline ] { statement newline }
header     = "task" name "period" nat "deadline" nat "fresh" nat
statement  = "input" name ":" type "at" nat
           | "output" name ":" type "at" nat "fallback" literal
           | "state" name ":" type "=" literal
           | "let" name "=" expression
           | "delay" name "=" expression "for" nat [ "within" nat ]
           | ("rise" | "fall") name "=" expression
           | "next" name "=" expression
           | "write" name "=" expression
           | ("assert" | "requires" | "ensures") expression
type       = "bool" | "int" "[" integer "," integer "]"
literal    = "true" | "false" | integer
atom       = literal | name | "(" expression ")" | "!" atom
           | ("min" | "max") "(" expression "," expression ")"
           | "select" "(" expression "," expression "," expression ")"
           | "result" "(" name ")"
expression = atom { binary atom }
binary     = "||" | "&&" | "==" | "!=" | "<" | "<=" | ">" | ">="
           | "+" | "-" | "*" | "/"
```

A final newline is optional. Identifiers start with an ASCII letter, continue with letters, digits or underscores and contain at most 48 characters. Names are case-sensitive. Integers use decimal notation. Only integer literals take a leading minus. Use `0 - x` for arithmetic negation. Durations are unsigned 32-bit quantities. Require `0 < deadline <= period` and positive freshness.

| Increasing precedence | Operators |
|---|---|
| 1 | `\|\|` |
| 2 | `&&` |
| 3 | `== !=` |
| 4 | `< <= > >=` |
| 5 | `+ -` |
| 6 | `* /` |
| 7 | `!` |

Binary operators associate to the left. Types are separate. Boolean equality and integer equality both work. Ordering, arithmetic, `min` and `max` require integers. `select(condition, yes, no)` takes a Boolean and two arms of the same kind. Its inferred range is the union's interval hull. Both arms and both logical operands execute. A branch guard cannot hide a potential division by zero.

## Clocked tasks

```text
task Ready period 1000 deadline 180 fresh 150
clock jitter 10
input present : bool at 0
output pulse : bool at 0 fallback false
delay ready = present for 2000 within 3115
rise began = ready
write pulse = began
```

A high begins with zero elapsed time at its first observation. On a continued high the delay compares the span between timestamps with its duration. The optional `within` sets a budget from first high observation to handoff of the first qualifying scan. `rise` detects false to true and `fall` true to false. Both start with previous value false. Use these after preconditions, only in tasks with a clock declaration. Each source expression must be Boolean. Time values are positive whole microseconds except that jitter may be zero.

Use consecutive local job numbers and supply the actual snapshot offset. Rejected scans reset memory, including edge history. The [clock guide](clock.md) derives the exact response budget and covers missing jobs, task restart, multi-rate links and the measured work guard. [Experiment in the browser](https://ox24.github.io/clockwing/timer.html).

## Storage and scan order

- An input or output starts at a byte offset in its own 128-byte image. Boolean values occupy one byte, encoded 0 or 1. Integers occupy four bytes, little-endian two's complement, with inclusive signed 32-bit bounds. Input and output offsets may coincide. Overlaps within one image are errors.
- Each state cell has a literal initial value. Up to 16 cells persist across scans. A clocked task reserves two for the local job check. Each delay uses two more and each edge uses one. An ordinary state reference always reads the old value. `next` stages a replacement. Swapping two state values therefore needs no temporary.
- `let` binds an immutable value. Ordinary references must follow their declarations. Each state and output has exactly one writer. A missing or duplicate writer is a compile error. Unmapped output bytes are zero.
- `requires` is an executable Boolean precondition before writers and assertions. A false precondition rejects the scan. Use it to constrain input combinations. The interval checker still considers the whole declared box.
- `assert` monitors an intermediate property. `ensures` ends the task with a postcondition. Within a postcondition, `result(x)` reads the staged output or next state for an assigned destination. Only further postconditions may follow.
- The kernel exits on the first failure. A successful final time check commits all candidate state and exposes the candidate image. A failed check resets all states to their initial values and exposes the complete fallback image. The next valid invocation starts from that initial state. Applications requiring manual rearming must enforce that policy in the supervisor or explicitly model it.

The source is limited to 64 KiB, nesting to 32 expression levels and the lowered program to 256 instructions. Run `clockwing ir TASK` to see source lines and operand slots. Constants, reads, arithmetic, gates and writes cost slots. Aliasing a register using `let` does not. The core has no user loops, recursion, calls, exceptions, pointers, heap, locks, floating point or unbounded queues. Use state for a bounded piece of work each period.

## Trace format

Each non-comment row is whitespace-separated.

```text
expected_generation received_generation valid age_at_snapshot start elapsed input_0 ... input_n
```

Counters and times are unsigned 32-bit integers. `valid` is 0 or 1. Both `start` and `elapsed` are measured from the nominal release. The final gate adds the reserved commit time. Supply inputs in declaration order. A byte value of 2 lets a trace test an invalid Boolean. Compare [examples](../traces) with `clockwing run TASK HOST TRACE`. An invalid trace fails the command. Fault rows are successful replays of a rejected scan.

## Connecting tasks

Use a [route](routes.md) when one controller sends its output to another at a different rate. `fresh` covers the newly received chain of reads. A receiving node can also set `history` in the route to bound earlier input samples that contribute through state.

## Further experiments

1. Change `phase 180` to `phase 110` in a copy of the PAC profile. The local deadline still fits. The sensor may arrive five ticks too late.
2. Change the limiter postcondition to `ensures result(command) == request`. Z3's second answer becomes `sat` because some requests must be clipped.
3. Replace the diverter assertion with `assert !open` and run `prove`. Two consecutive input rows `1 1 0` demonstrate the failure.
4. Schedule both the filter and thermal controller with `local.host`. Their phase-zero slots collide. Assign `slow.host` to the thermal controller and repeat.
