# Task and block reference

Start with [the function language](functions.md) for new code. This reference describes the original notation for explicit port layouts, timed blocks and existing deployments.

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
program    = { block } header newline [ "clock" "jitter" nat newline ] { statement newline }
block      = "block" name newline { member newline } "end" newline
member     = ("input" | "output") name ":" type | common
header     = "task" name "period" nat "deadline" nat "fresh" nat
statement  = "input" name ":" type "at" nat
           | "output" name ":" type "at" nat "fallback" literal
           | common
common     = "state" name ":" type "=" literal
           | "use" name "=" name "(" [ binding { "," binding } ] ")"
           | "let" name "=" expression
           | "delay" name "=" expression "for" nat [ "within" nat ]
           | ("rise" | "fall") name "=" expression
           | "next" name "=" expression
           | "write" name "=" expression
           | ("assert" | "requires" | "ensures") expression
binding    = name "=" expression
type       = "bool" | "int" "[" integer "," integer "]"
literal    = "true" | "false" | integer
atom       = literal | name [ "." name ] | "(" expression ")" | "!" atom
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

## Reusable blocks

A block is a statically instantiated subprogram. It has typed inputs, exported values, local bindings and optional private state. A task alone owns physical ports, release timing, freshness and the full fallback policy. The complete [Merge example](../blocks/merge.cw) composes two levels of blocks.

```text
block Confirm
input request : bool
input clear : bool
output ready : bool
state previous : bool = false
requires !request || clear
next previous = request
write ready = previous && request
ensures !result(ready) || clear
end

task Gate period 1000 deadline 180 fresh 180
input button : bool at 0
input allowed : bool at 1
output grant : bool at 0 fallback false
use line = Confirm(request = button && allowed, clear = allowed)
write grant = line.ready
ensures !result(grant) || allowed
```

- Declare blocks before the task. Each can instantiate earlier definitions. There is no recursive call stack, dynamic dispatch or implicit capture of caller variables. Block inputs omit `at`. Block outputs omit both `at` and `fallback`.
- Each `use` creates a distinct state instance. Pass exactly one named expression for each input, in any order. Kinds must agree and inferred ranges must be contained in the formal ranges. A caller reads exported values as `instance.output`. Private state and local names stay inside the block.
- Each instance executes in source order on the task clock. Selecting a result with `select` cannot suppress a state update. To hold a value, specify the hold in the block's next-state equation. The task stages all outputs and updates together. A rejection resets **every** instance, including one that had already computed a candidate.
- A task-level `requires` restricts the domain. A block-level `requires` must hold at each call. The compiler turns it into a checked assertion. In the example above, passing `request = button` without gating it violates the contract as soon as the button is true and access is denied.
- `clockwing ir blocks/merge.cw` lists instance paths, pin registers, source lines, slot spans and cell locations. Spans are half open. A parent span can include nested calls. Each cell belongs to the task or one specific instance.
- Programs allow at most 32 definitions, 32 inputs and 32 outputs per block, 64 instantiated blocks including nested uses, and depth 12. The 256-instruction and 16-cell budgets apply to the **expanded task**. A block that only passes through a register may cost no new slots or cells. The instance and depth limits still apply.
- Timers inside blocks use the task's clock. In [Pair](../blocks/pair.cw) two instances have three private cells each and share one two-cell clock check. [Stereo](../blocks/stereo.cw) uses signed input intervals and a private peak history for each channel.

[Try the interlock](https://ox24.github.io/clockwing/core.html#blocks) · [Review the ownership proof](origin.md) · [Compose several tasks](systems.md)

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

## Storage and evaluation order

- An input or output starts at a byte offset in its own 128-byte image. Boolean values occupy one byte, encoded 0 or 1. Integers occupy four bytes, little-endian two's complement, with inclusive signed 32-bit bounds. Input and output offsets may coincide. Overlaps within one image are errors.
- Each state cell has a literal initial value. Up to 16 cells persist across scans. A clocked task reserves two for the local job check. Each delay uses two more and each edge uses one. An ordinary state reference always reads the old value. `next` stages a replacement. Swapping two state values therefore needs no temporary.
- `let` binds an immutable value. Ordinary references must follow their declarations. Each state and output has exactly one writer. A missing or duplicate writer is a compile error. Unmapped output bytes are zero.
- `requires` is an executable Boolean precondition before writers and assertions. A false precondition rejects the scan. Use it to constrain input combinations. The interval checker still considers the whole declared box.
- `assert` monitors an intermediate property. `ensures` ends the task with a postcondition. Within a postcondition, `result(x)` reads the staged output or next state for an assigned destination. Only further postconditions may follow.
- The kernel exits on the first failure. A successful final time check commits all candidate state and exposes the candidate image. A failed check resets all states to their initial values and exposes the complete fallback image. The next valid invocation starts from that initial state. Applications requiring manual rearming must enforce that policy in the supervisor or explicitly model it.

The source is limited to 64 KiB, nesting to 32 expression levels and the lowered program to 256 instructions. Run `clockwing ir TASK` to see source lines and operand slots. Constants, reads, arithmetic, gates and writes cost slots. Aliasing a register using `let` does not. The expanded code has no user loops, recursion, dynamic calls, exceptions, pointers, heap, locks, floating point or unbounded queues. Use state for a bounded piece of work each period.

## Testing a specification

The compiler checks whether the implementation meets its promises. A different question is whether those promises leave an unintended choice. Run `clockwing contract examples/thermal.cw --case 60,0` to inspect all assignments, or `clockwing contract paper/examples/complete.cw --state --require-unique` to require a proof of agreement. A deliberate choice is legal in Clockwing. See [contract determinacy](contracts.md).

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
