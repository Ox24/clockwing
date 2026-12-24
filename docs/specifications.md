# Proving a property outside the source contract

A source contract can be true and still describe the wrong function. In [motion.cw](../programs/motion.cw) each child returns the difference from its own previous sample. The parent returns those child results in order. Change just the first argument.

```clockwing
let dx = step difference(p.y);
let dy = step difference(p.y);
```

Both children still compute a difference. The parent still returns the two child results. With zero history, `motion(Point { x: 1, y: 0 })` now returns `Motion { dx: 0, dy: 0 }`. The intended first coordinate is `1`. A separate mathematical specification relates the coordinates of the **original argument** to the outputs and the next values of both private cells. Lean proves that the edited function satisfies its own source contracts and violates this specification.

## Reproduce the checks

Use a trusted checkout, the [pinned tools](../README.md#build-and-reproduce) and a release build of the compiler. To run in an extracted native kit add `--kit` to the Python command.

```sh
cargo build --release --locked
python tools/programs.py --proof
```

The driver generates a fresh proof from each source file, appends the reviewed Lean supplement and checks the combined file with Lean. For the two negative cases it edits a temporary copy and reuses the original specification verbatim. Each check must produce its named theorem with only the allowed standard axioms. A rejected proof script, timeout or solver failure is a **failed test**, even on a negative case.

| Program | Independent claim | Evidence |
| --- | --- | --- |
| [Center a buffer](../programs/center.cw) | At every declared size, subtract the mean truncated toward zero from each sample. | [Center.determined](../programs/Center.lean.inc) derives the unique mathematical result from the two equations for any positive length. `Center.exact_source` binds the supplied code to that formula for each of the four sizes, with every output offset and no state writes. |
| [Channel](../programs/channel.cw) | The division payload agrees with mathematical truncation toward zero. Signed overflow, zero division and an absent channel return no value. | [Channel.exact_source](../programs/Channel.lean.inc) checks both functions, their complete argument ranges and every write. |
| [First match](../programs/search.cw) | Return the first matching index according to Lean’s `List.idxOf?`, including a duplicate key and a miss. | [Search.first_index](../programs/Search.lean.inc) proves an induction over arbitrary lists. `Search.implementation` checks the four-element specialization against the actual instructions. `Search.exact_source` binds it to the supplied source and domain. |
| [Two independent histories](../programs/motion.cw) | From zero state, the sum of all returned differences is the last input, or zero for an empty history. | [Motion.reconstruction](../programs/Motion.lean.inc) proves existence of a successful mathematical execution for every finite sequence of valid inputs. The result follows by induction over that execution. |
| Search with an extra `requires { key != 7 }` | The new precondition excludes a valid input. | [Search.excluded_key](../programs/Search.reject.lean.inc) proves the negation of the original specification with an all-zero array and key 7. |
| Motion with both children reading `p.y` | The result contradicts the intended coordinate mapping. | [Motion.wrong_axis](../programs/Motion.reject.lean.inc) proves the negation with the point above and the initial state. |

## State your own claim

Inspect the module’s register listing with `clockwing ir programs/search.cw` for the layout. Generate the library proof with `clockwing verify programs/search.cw --lean`. The proof includes all definitions, the source bytes and a checked equation recovering them in declaration order. It has no dependency on a clock, profile or physical target.

The [proof interface](../proofs/Library.lean) is part of every such proof. Here is the signature used by the search supplement.

```lean
theorem exact_source : Functions.Refines source "find" legal specification := by
  apply Functions.refines verified expanded Definition0.expected (by simp) (by decide +kernel)
  · intro a old
    change domain a old 0 [] Definition0.Scan.program ↔ _
    simp only [Definition0.Scan.program,domain,asks,and_true, true_and,legal,symbol]
  · intro a old _
    exact ⟨implementation a old, rfl⟩
```

1. Define `legal a old` from the intended argument types and permitted prior states. Each `Values` argument is a map from natural-number locations to mathematical integers. Input fields use byte offsets. Previous state uses cell indices. The proof requires **both directions** between this predicate and the reconstructed source domain. A stricter precondition cannot silently remove a case from the external claim.
2. Define `specification a old out next` without consulting the implementation. The last two arguments are complete ordered lists of location and value pairs. Output locations are byte offsets, and state updates use cell indices. For the search program, `some(2)` writes `[(0,1),(1,2)]`. Its miss writes `[(0,0),(1,0)]`. This last assertion fixes a hidden payload that ordinary source equality ignores.
3. Prove the result for all admitted inputs. `Functions.returned` and `Functions.updates` collect the actual assignments from the entire instruction list. They do not refer to guessed register indices. Use the checked expansion and the declared function name to tie the result to the original source. See [the full search proof](../programs/Search.lean.inc) for definitions and imports.
4. For properties across calls, supply an invariant over state. `Functions.histories` uses the invariant to establish successful execution for every finite list of accepted inputs. `Functions.Completed.deterministic` fixes the result sequence and final state. In the motion proof, each previously accepted coordinate fits the declared signed 16-bit range. Adjacent differences cancel when added.

To try a proof of your own, start from a reviewed supplement and combine it with the freshly generated proof. These Python lines preserve the input bytes on Windows and Unix. Run them in a trusted checkout with the CLI on the path.

```python
from pathlib import Path
import subprocess

generated = subprocess.check_output(
    ["clockwing", "verify", "programs/search.cw", "--lean"]
)
claim = Path("programs/Search.lean.inc").read_bytes()
subprocess.run(
    ["lean", "--tstack=65536", "-j1", "--stdin"],
    input=generated + b"\n" + claim, check=True,
)
```

Lean files can execute code. Review what you run, including the compiler and any proof supplement. For an independent check of a delivered entry, use [the fixed reviewer](origin.md) with the source, host data and guest bytes. It does not accept a submitted proof as executable input.

## Scope of the results

The extra theorems concern the checked integer semantics of **successful function calls**. They do not by themselves prove that every host input is valid, that a scheduler provides enough service, or that a physical device meets a deadline. An interrupted or refused motion call can reset both histories. Apply the reconstruction result separately to each segment beginning from zero. The [deployment proofs](verification.md) and [host replay](functions.md#simulate-timed-calls) address those other questions. No general equivalence between the source debugger and the compiler is assumed or proved here.
