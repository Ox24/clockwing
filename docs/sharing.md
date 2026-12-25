# Sharing pure calculations

[Open the detector](https://ox24.github.io/clockwing/editor.html?example=pulse&panel=ir) · [Run the larger example](https://ox24.github.io/clockwing/editor.html?example=windows) · [Proof of equivalence](../proofs/Sharing.lean) · [Reproduction data](../research/results/sharing.json)

Use `shared fn` when several parts of a program ask for the same calculation. The compiler can assign a register it already computed to a later request. The guest has no cache, lookup or initialization step. It follows the same instruction schedule on every call under the execution model.

## Compute a frame statistic

Four complex samples arrive as two signed vectors. The instantaneous power of sample k is the sum of the squares of its in-phase and quadrature components. The program returns the total energy, the largest power and whether one sample accounts for more than half of the energy.

```clockwing
module Frames {
    shared fn power(i: i8, q: i8) -> int[0..=32768] {
        let p = i * i + q * q;
        assert p >= 0;
        return p;
    }

    export fn energy(xs: [i8; 4], ys: [i8; 4]) -> int[0..=131072] {
        return sum k in 0..4 { power(xs[k], ys[k]) };
    }

    export fn peak(xs: [i8; 4], ys: [i8; 4]) -> int[0..=32768] {
        var largest = 0;
        for k in 0..4 { largest = max(largest, power(xs[k], ys[k])); }
        return largest;
    }
}

import Frames.energy;
import Frames.peak;

struct Pulse { energy: int[0..=131072], peak: int[0..=32768], burst: bool }

fn detect(xs: [i8; 4], ys: [i8; 4]) -> Pulse
    ensures { result.burst == (2 * result.peak > result.energy) }
{
    let e = energy(xs, ys);
    let p = peak(xs, ys);
    return Pulse { energy: e, peak: p, burst: 2 * p > e };
}

entry detect every 500us deadline 146us fallback Pulse { energy: 0, peak: 0, burst: false };
```

The two exported functions can use the private helper independently. When `detect` calls both, each component pair is the same in both calls. Declaring the helper `shared` lets the second caller use the first caller's calculations. `Frames.energy` and `Frames.peak` can still be evaluated separately.

In the editor, choose **View IR** and select **Reused values**. The first entry in that list is request 39. The call inside `peak` needs the square of `xs[0]`. Request 8 computed that square inside `energy`. Both refer to register 8. **Source** selects the multiplication. **Call** selects its use in `peak`. **First use** selects its use in `energy`. Choose **Explicit checks** to see all eight assertions and the final postcondition.

Try removing `shared` from the second line. Run the tests again, then check the deadline using the same profile. The results are unchanged. The bound increases by 48 µs and exceeds the deadline.

## Check the implementation

Run these commands from the kit root with its executable on the path. On Windows, use `.\clockwing.exe` in place of `./clockwing`. Use an unused export directory.

```sh
./clockwing test projects/pulse/pulse.cw projects/pulse/pulse.cwt
./clockwing ir projects/pulse/pulse.cw --slots
./clockwing verify projects/pulse/pulse.cw
python tools/review_library.py projects/pulse/pulse.cw --json
./clockwing check projects/pulse/pulse.cw profiles/local.host
./clockwing simulate projects/pulse/pulse.cw profiles/local.host projects/pulse/pulse.cwr
./clockwing verify projects/pulse/pulse.cw profiles/local.host --emit checked-pulse
python tools/review.py projects/pulse/pulse.cw profiles/local.host checked-pulse/program.wasm
```

The first input in the call script has powers 9, 0, 16 and 0. The expected return is `Pulse { energy: 25, peak: 16, burst: true }`. The second call exercises the exact deadline. The third runs one microsecond late and returns the fallback with a fault code. The fourth splits the energy evenly between two samples. The last call returns the same fields as the fallback with a successful status.

| Program | Requests | Retained | Assertions | Response bound | Deadline |
|---|---:|---:|---:|---:|---:|
| Ordinary `power` | 82 | 82 | 8 | 194 µs | 146 µs, refused |
| Shared `power` | 82 | 58 | 8 | 146 µs | 146 µs, admitted |
| [Overlapping windows](../projects/pulse/windows.cw) | 542 | 248 | 64 | 526 µs | 526 µs, admitted |

The illustrative profile prices a retained instruction at 2 µs and reserves 10 µs each for jitter, fixed work and commit. The admission test requires a worst-case bound no greater than the deadline. The equality cases have no timing margin. Reducing either admitted deadline by 1 µs causes refusal. Both programs reserve the same 1,280-byte reference workspace and one 64 KiB guest memory page. A different target requires its own worst-case costs, service, runtime stack and I/O evidence.

The detector's direct guest is 3,396 bytes. Its maximum matching pair of calls to `begin` and `finish` executes 597 guest opcodes in the model. The corresponding figures for the larger guest are 13,052 bytes and 2,581 opcodes. Register instructions, guest opcodes and physical execution times are three different quantities.

## The language rule

- The modifier appears immediately before `fn`. Inside a module, write `export shared fn` to make the name public. A function, parameter or local may still be named `shared`.
- A shared function cannot declare persistent cells or invoke `step`, even through a wrapper. It may have a contract, local mutation, checked arithmetic, bounded iteration and earlier pure callees. It may itself be an entry.
- Each candidate has a context. It records the enclosing state owner, concrete function including size, guard and flattened arguments. The compiler distinguishes literal values from register occurrences. Two aliases of the same export resolve to one definition. Distinct specializations and distinct state owners stay separate.
- A register can be reused only for an identical literal, Boolean inversion, binary operation or selection on already assigned operands within that context. The compiler keeps operand order. It does not infer that independent parameters are equal, even if a test supplies the same value.
- Each input, state read, precondition, assertion, postcondition, state update and return write retains its own instruction. Ordinary literal pooling within a call is counted separately and precedes this transformation. Two identical literals *within* a shared call can still coincide even when no other call has matching arguments.
- The limit is 1,024 logical requests and 256 retained instructions per expanded program. The existing call, loop, type and workspace limits also apply. An operation budget counts the retained instructions charged to the call, including its callees. A call may reuse every calculation and still incur a check.

## What Lean establishes

The [independent reader](../proofs/Functions.lean) obtains both the full instruction list and the retained one from the same source. The [validator](../proofs/Sharing.lean) walks them in order. A new register must equal the original instruction after renaming its operands. A reused register must already exist and hold exactly the permitted instruction. Forward references, missing checks, changed destinations and extra writes cause rejection.

The simulation relates the value of every earlier request to its assigned register. A different register number can denote the same mathematical value. If no earlier promise failed, an earlier division also satisfied the nonzero and range checks. If a promise failed, the first failure in the original list must map to the first failure in the retained list. The argument does not assume that execution succeeds.

| Evidence | Claim |
|---|---|
| `LibraryProof.slots` and `ReviewLibrary.slots` | The ordered register numbers agree with the independent expansion for every definition. The reviewer's JSON lists the numbers for each definition that reuses a value. |
| `LibraryProof.sharing` and `ReviewLibrary.sharing` | Every definition preserves initialization constraints, admitted inputs, success or failure, returned fields and staged writes. The full computation has an admissible initial call and satisfies its obligations. |
| `ClockwingSharing.histories` | For any initial state, both programs admit the same successful finite histories with identical return streams and final state. |
| `Origin.slots` and `Origin.sharing` | The emitted assignment agrees with the selected source. The retained image is the one used for admission, decoding and the service bound of the delivered guest. |
| `Review.sharing` | A fixed independent checker binds the same equivalence to the submitted source, profile and exact binary. |
| `Pulse.exact_source`, `Pulse.burst` and `Pulse.unique` | A [separate specification](../projects/pulse/Meaning.lean.inc) relates the actual input components to all output fields. A strict majority exists precisely when the flag is true, and at most one sample can have it. |

`ir --slots` and **Save table** export tab-separated data. `request` and `slot` are zero-based. `first` is the earliest request for the retained register. Source lines and function names support navigation. The formal mapping concerns register numbers. Printed labels, source positions and the editor itself are outside that theorem.

The interval proof also recognizes the square of one register. Equal ranges alone are insufficient. Two signed inputs can have the same limits and opposite signs. The [negative checks](../tools/CheckSharing.lean) include that case, an overflowing square, a zero divisor and altered assignments.

## Larger programs and limits of the evidence

```clockwing
shared fn power(i: i8, q: i8) -> int[0..=32768] {
    let p = i * i + q * q;
    assert p >= 0;
    return p;
}

fn windows(xs: [i8; 15], ys: [i8; 15]) -> [int[0..=262144]; 8] {
    return map k in 0..8 { sum j in k..(k + 8) { power(xs[j], ys[j]) } };
}

entry windows every 1ms deadline 526us fallback [0; 8];
```

There are 64 power evaluations and 15 distinct sample pairs. The 49 repeats save six operations each. Their 49 assertions remain. The full computation is a mathematical reference that exceeds the executable instruction limit. It does not produce a second runnable guest of 542 instructions.

A controlled [comparison](../research/sharing.mjs) used eight calculations in eleven calling patterns. In 88 pairs, 48 programs used fewer instructions and the other 40 produced identical guests. Under the example prices 20 ordinary programs and 40 shared programs met an 80 µs deadline. All 35,200 simulated calls agreed on the output bytes and fault codes. Of 392 failing input pairs counted once per program pair and guard setting, 176 had a different first failing register. The assignment located the original check in every case.

```sh
node research/sharing.mjs --kit --check
python tools/test_sharing.py --kit --full
```

A separate [boundary test](../tests/sharing.rs) checks the limits independently. It combines n calls of an m-term sum with two unshared 75-term sums of the same byte x. Expansion requests mn + 151 operations and retains m + n + 150. For m = 9 and n = 97, both limits are attained. The program returns 1,023x on all 256 signed byte inputs, including −130,944 for −128. Under the local profile, 256 instructions cost 512 µs and the full response bound is 542 µs. Exceeding only the logical limit with 1,025 (m = 19, n = 46) leaves 215 retained instructions. Exceeding only the retained limit with 257 (m = 8, n = 99) needs 943 requests. Both programs are rejected. The independent reader checks the accepted assignment and guest, and rejects both larger sources. These boundary tests are separate from the 88 pairs.

The finite comparison runs the Lean evaluator. The verification commands and example tests check actual proofs in the kernel. A deployment still needs target-specific evidence. See [the complete limits](functions.md#limits-of-this-implementation) and [the verification guide](verification.md).
