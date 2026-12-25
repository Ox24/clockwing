# Restarting a stateful instance

[Try the decoder](https://ox24.github.io/clockwing/recovery.html) · [Nested state](../projects/recovery/parallel.cw) · [Recovery after message loss](../projects/recovery) · [Language grammar](syntax.md)

A stateful function can outlive a logical operation. A decoder may have half an integer in its registers when a new message starts. A parser can discard a partial record while a counter continues to track the number of records processed. Clockwing gives the caller control over the lifetime of each child’s state.

## Start a new value on this call

Here is the complete program from [decode.cw](../projects/decoder/decode.cw). The helper `collect` stores two seven-bit digits and the number of digits received.

```clockwing
enum Token { Idle, More, Done(u16), Overlong, Overflow, Fault }
type Digit = int[0..=127];

fn collect(byte: u8) -> Token {
    state used: int[0..=2] = 0;
    state low: Digit = 0;
    state mid: Digit = 0;

    if used == 0 {
        if byte < 128 { return Token.Done(byte); }
        low = byte - 128;
        used = 1;
        return Token.More;
    }
    if byte == 0 { return Token.Overlong; }
    if used == 1 {
        if byte < 128 { return Token.Done(low + 128 * byte); }
        mid = byte - 128;
        used = 2;
        return Token.More;
    }
    if byte > 3 { return Token.Overflow; }
    return Token.Done(low + 128 * mid + 16384 * byte);
}

fn decode(byte: u8, first: bool) -> Token
    ensures { (result == Token.Idle) == !(open || first) }
    ensures { after(open) == (result == Token.More) }
{
    state open: bool = false;

    let token = step collect(byte) restart if first;
    let active = open || first;
    open = active && token == Token.More;
    return if active { token } else { Token.Idle };
}

entry decode sporadic 500us deadline 300us fallback Token.Fault;
```

The child consumes the current byte even on a restart. If `first` is true on two consecutive calls, the child sees its initial state twice. The caller still sees its own previous value of `open`. The [complete example](../projects/decoder) includes a reference encoder, executable boundary cases and a proof about both programs.

| Byte (hex) | First | Return value | Effect |
|---|---|---|---|
| FF | true | `More` | Save the low seven bits. |
| FF | false | `More` | Save the next seven. |
| AC | true | `More` | Discard the partial value and consume AC as a new low digit. |
| 02 | false | `Done(300)` | Close the stream with 44 + 128 × 2. |
| 03 | false | `Idle` | Ignore an unmarked byte outside a value. |

The marker carries information the decoder cannot infer. Replace AC by 03 and omit the marker. FF FF 03 is a valid encoding of 65,535. There is no local error to catch.

## Evaluation and cost

A `step` is a named instance at function scope. It runs once per activation, outside branches and loops, before any possible early return. A restart is a condition on the state it reads. The condition cannot suppress the call.

1. Evaluate arguments in the caller, then evaluate the optional Boolean expression once. Bind the new name only after the call succeeds. An inherited restart does not skip the expression or its checks.
2. Combine the local flag with the inherited flag using Boolean OR. Descendants inherit the combined value. Other instances retain their own flags.
3. Check the stored invariant on entry. For each cell, select its declared initial value when the flag is true, otherwise its old value. This selection preserves the cell’s full type, including option tags and payloads.
4. Evaluate the child’s preconditions, body and postconditions using that selection. In a postcondition the cell name denotes the selected input and `after(cell)` denotes the proposed update. Check invariants on proposed values.
5. Commit every staged update together at the outer boundary. A fault discards staged writes and restores the entire entry’s initial state. A timed entry then returns its declared fallback. Resetting after a late handoff cannot undo the missed deadline.

A step may still fail a precondition on restart. The invariant must include the initial values even if a precondition would exclude them. Conditions and state selections consume instructions. The compiler counts selection in the child budget and includes all work in the entry bound. Storage is fixed before execution. No new instance is allocated by a restart.

The Rust [compiler](../src/compiler/functions/lower/) and [trace interpreter](../src/compiler/functions/interpret/) implement the rule separately. Lean [parses the clause](../proofs/FunctionSyntax.lean), [checks its type](../proofs/FunctionCode.lean) and [expands the child](../proofs/Functions.lean) using `restartAt` and `onRestart`. The checked meaning of a Clockwing program is the independently expanded instruction sequence. A proof about that sequence does not establish that every informal reading of the source is correct. The application proofs below state the intended behavior separately.

## Check the scope

In [parallel.cw](../projects/recovery/parallel.cw), each call to `delay` owns one cell initialized to 3 and a child cell initialized to 7. Both return their previous values before saving the new byte. The first call saves 15 on the left and 100 on the right. Choose which flag to set on the second call.

| Left parent | Left child | Left outputs | Right outputs |
|---|---|---|---|
| false | false | 15, 15 | 100, 100 |
| false | true | 15, 7 | 100, 100 |
| true | false | 3, 7 | 100, 100 |
| true | true | 3, 7 | 100, 100 |

```sh
clockwing eval projects/recovery/parallel.cw 'parallel(15,100,false,false)' 'parallel(28,101,false,true)'
clockwing trace projects/recovery/parallel.cw 'parallel(15,100,false,false)' 'parallel(28,101,true,false)'
clockwing test projects/recovery/parallel.cw projects/recovery/parallel.cwt
clockwing verify projects/recovery/parallel.cw
```

In a trace, `restart` shows each selected initial cell. A `reset` records a failed activation. The [sibling theorem](../projects/recovery/Parallel.lean.inc) checks a stronger property than the table. On completed histories the right outputs depend only on right inputs and the initial right state. A fault at the root resets both branches.

## Check timing and recovery separately

The receiver in [receive.cw](../projects/recovery/receive.cw) marks a discontinuity with `restart if status != Status.Next`. It may keep an ordering anchor while discarding its previous sample. This separates deciding which message arrived from deciding whether a difference is meaningful.

The local profile uses invented prices of 10 µs jitter, 10 µs fixed work, 2 µs per retained instruction and 10 µs for commit. With `n` instructions the response bound is `30 + 2n` µs. The four programs use a 1,280-byte workspace and each standalone WebAssembly instance reserves one 64 KiB page. The workspace is part of the memory model. It is not a bound on a host process, a driver or its stack.

| Entry | Activation | Cells | Instructions | Response / deadline (µs) | Guest bytes | Maximum paired opcodes |
|---|---|---:|---:|---:|---:|---:|
| [decode](../projects/decoder/decode.cw) | Sporadic, minimum gap 500 µs | 4 | 113 | 256 / 300 | 4,170 | 685 |
| [parallel](../projects/recovery/parallel.cw) | Every 1 ms | 4 | 29 | 88 / 250 | 1,994 | 245 |
| [transmit](../projects/recovery/transmit.cw) | Every 1 ms | 2 | 52 | 134 / 150 | 2,800 | 426 |
| [receive](../projects/recovery/receive.cw) | Every 1 ms | 5 | 140 | 310 / 350 | 4,834 | 748 |

The opcode count covers a matched `begin` and `finish` in the closed guest model. It does not include host transfers. Its units differ from the instruction prices above. For each entry, the check at the response bound passes and a deadline 1 µs shorter fails. The CPU, I/O and network assumptions require independent justification for any target.

Cold startup, recovery from lost data and timely execution are separate properties. The [two-endpoint example](../projects/recovery) proves which two samples may participate, the delivery conditions for the first new output and why loss without a bound gives no finite recovery time.

## Reproduce the checks

Use a trusted native kit in an isolated environment with the pinned Lean and Z3 versions. Use a fresh directory name for each emission. Run from the kit root.

```sh
clockwing verify projects/decoder/decode.cw profiles/local.host --emit decoder-check
python tools/review.py projects/decoder/decode.cw profiles/local.host decoder-check/program.wasm
python tools/test_recovery.py --kit --full
node research/decoder.mjs --kit --check
node research/recovery.mjs --kit --check
node research/mailbox-recovery.mjs --kit --check
```

In a source checkout, build the release inputs first and omit `--kit`. The [test driver](../tools/test_recovery.py) checks concrete replay, a reachable failure, source proofs, cross-program specifications, deadlines and independently decoded binaries. The last three commands compare the stored studies with new executions. See [experiment methods](../research/README.md) for what each comparison covers.
