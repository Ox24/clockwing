# What belongs in a real-time programming language?

An application may transform a buffer, search a set of ready jobs, decode an event or retain a filter history. What those computations share is a limit on resources and an obligation to complete in time. A period, a network connector and a port map are separate choices.

## Design criteria

1. A function over ordinary data must run in a unit test with no clock, device or scheduler. It must be possible to reuse it in another function and to change its release policy without rewriting its body.
2. The caller must be able to bound work, persistent storage, temporary storage and blocking. An optimistic average for one common input cannot justify a hard deadline.
3. An obligation names its origin and endpoint. Arrival, dispatch, returning a value, publishing a message and physical actuation are different events. A latency proof needs a statement about one of them.
4. A failure must have observable semantics. A stale input, an invalid argument and losing the processor are distinct. A program that never runs cannot publish its own fallback.
5. The proof should identify the exact program, configuration and executable. It should make visible which assumptions still belong to the target.

## Evidence that informed the design

| System or model | What it makes explicit | Consequence for Clockwing |
|---|---|---|
| [Rattle guide](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/GUIDE.md) and [threat model](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/THREAT_MODEL.md) | Function contracts and what a proof of the intermediate representation assumes about the compiler. | Attach contracts to typed function signatures. Distinguish conformance, independence from underspecification, executable identity and time. |
| [SPARK and Ravenscar](https://docs.adacore.com/spark2014-docs/html/ug/en/source/concurrency.html) and [RTIC](https://rtic.rs/2/book/en/) | Restrictions on task lifetimes, shared resources and synchronization make interference analyzable. | Give each running instance private state and bounded value transfers. Do not silently include arbitrary callbacks, locking or allocation in a guaranteed path. |
| [Timed C](https://people.kth.se/~dbro/papers/natarajan-broman-2018-timed-c.pdf) and [Lingua Franca](https://www.lf-lang.org/docs/0.6.0/writing-reactors/deadlines/) | Different timing points carry different meanings. A constraint on reaction invocation says little about its completion cost. | Define a release-relative completion obligation. Include all failure and publication steps. |
| [Linux deadline scheduling](https://docs.kernel.org/scheduler/sched-deadline.html) and [Prosa](https://prosa.mpi-sws.org/results.html) | Periodic and sporadic releases have different arrival assumptions. Schedulability is a property of a workload and a service model. | Keep activation policy outside the computation. A lower bound on spacing gives no upper bound on the next arrival. |
| [seL4 scheduling contexts](https://docs.sel4.systems/Tutorials/mcs.html) | Budget availability depends on replenishment. | Specify the service needed in each relevant time window. A utilization percentage alone cannot justify a short response deadline. |
| [Ada static expressions](https://ada-lang.io/docs/arm/AA-4/AA-4.9/) and [constant evaluation in Rust](https://doc.rust-lang.org/reference/const_eval.html) | Arithmetic in declarations needs clear rules for evaluation and overflow. | Use a small integer grammar with no calls to user code. The same expressions can describe a buffer, its last index and an operation budget. [Check intermediate values in Lean](../proofs/Constants.lean). |
| [Generic units in SPARK](https://docs.adacore.com/live/wave/spark2014/html/spark2014_rm/generic-units.html) and [constant parameters in Rust](https://doc.rust-lang.org/reference/items/generics.html#const-generics) | A compile-time value can affect an instance's types and legality. | Use an explicit finite interval of sizes. Check every declared member for a library claim. Check the concrete entry for a deployment. |
| [OCaml variants](https://ocaml.org/manual/5.3/coreexamples.html), [Rust enumerations](https://doc.rust-lang.org/reference/items/enumerations.html) and [Zig tagged unions](https://ziglang.org/documentation/master/#Tagged-union) | A case can determine which data the caller may read. In a bounded runtime the choice of representation also affects layout and proof obligations. | Require one exhaustive match, allow one typed value per case and give every component a fixed offset. The [equality proof](../proofs/Projection.lean) accounts for fields hidden by an inactive case. |
| [Giant-step assertion checking](https://doi.org/10.4204/EPTCS.338.10), [Why3 counterexamples](https://why3.gitlabpages.inria.fr/why3/manpages.html) and [Kani concrete playback](https://model-checking.github.io/kani/reference/experimental/concrete-playback.html) | A solver model, an executable failure and a weak specification need different evidence. | Search for a prefix from declared initial state. Replay the printed calls and [check the violation in Lean](verification.md#check-a-counterexample). Keep tests of the intended result separate. |
| [JACK callback rules](https://jackaudio.org/api/group__ClientCallbacks.html), [CMSIS-DSP filters](https://arm-software.github.io/CMSIS-DSP/v1.17.1/group__FIR.html) and [fixed-capacity collections](https://docs.rs/heapless/latest/heapless/) | Buffer boundaries, state size and operations that may block matter in applications well beyond machine control. | Make fixed arrays, iteration and private history direct language concepts. Ordinary blocking I/O stays in the host. |

## Module design

[Néron, Tolmach, Visser and Wachsmuth](https://doi.org/10.1007/978-3-662-46669-8_9) separate the structure of scopes from the lookup of a declaration. Clockwing uses an ordered list of completed interfaces and one local binding map. A reference can only target a declaration already in scope. This is enough for the present nonrecursive functions. It does not require the full machinery of a general scope graph.

[Rust visibility](https://doc.rust-lang.org/reference/visibility-and-privacy.html) and [OCaml modules](https://ocaml.org/manual/5.3/moduleexamples.html) both provide ways to keep implementation details local. Clockwing uses a private default inside named modules. A public interface contains explicit function exports. A local alias imports one function or a complete size family. A project can still use a shared top level. We have no abstract exported types, wildcard imports or independent compilation.

A function import controls which implementation an ordinary call can use. Rattle also has [imports for proof terms](https://github.com/anthropics/rattle/blob/main/rattle/docs/REFERENCE.md). These are separate design questions. The Clockwing [interface proof](../proofs/Interfaces.lean) connects a visible name to a source declaration. Functional correctness and timing still require separate evidence about what the selected code does.

## Sharing and proof obligations

[CompCert](https://compcert.org/doc/html/compcert.backend.CSE.html) uses value numbering over extended basic blocks. [Monniaux and Six](https://doi.org/10.1145/3461648.3463850) describe verified global common subexpression elimination and loop-invariant code motion. Clockwing has a smaller problem after bounded expansion. Every operand already refers to an earlier instruction. Reusing an earlier result does not move an operation across a branch or require a runtime lookup.

A failure location is observable in a Clockwing counterexample. We therefore check two outputs of compilation, the retained instructions and their [assignment to original requests](sharing.md). An equivalence proof covers the first failed obligation even on an execution that violates the specification. A successful timing check on the smaller image remains separate from the proof that a particular binary and profile meet the deployment contract.

## Checking several projects together

[Leino and Wüstholz](https://doi.org/10.1007/978-3-319-21690-4_22) study fine-grained caching during program verification. [Why3 sessions](https://why3.gitlabpages.inria.fr/why3/manpages.html) can record and replay old proof attempts. Clockwing starts with a smaller trust question. If two documents are present in the same verification run, can one proved definition cover a position in the other document?

The [assignment rule](reuse.md) compares complete, closed source declarations and requires equality of independently reconstructed images. It consumes an earlier theorem in the same kernel session. This avoids trusting a supplied cache entry or importing a compiled proof environment from the producer. As the [Lean reference on proof validation](https://lean-lang.org/doc/reference/latest/ValidatingProofs/) explains, the reviewer still has to trust or inspect the intended statement and imports. The fixed reviewer and its local libraries remain within that boundary.

The cost of a simple prefix rule is measurable. In the [edit study](../research/results/reuse.json) it leaves 776 of 896 equal helper images for fresh verification. A future dependency analysis should identify a smaller relevant set of source declarations and compare the two policies against the same variants, including edited contracts, sizes and imports.

## State lifetime and interruption

[Bourke, Brun and Pouzet](https://doi.org/10.1145/3371112) give mechanized semantics and verified compilation for reset in a synchronous dataflow language. An important choice is which instance owns the history being discarded. Clockwing uses an unconditional child call with an optional [restart condition](recovery.md). Selection happens before the child reads its old values. An inherited request reaches every descendant. Arithmetic checks in the caller still run. The state transition commits together with its siblings on success. A runtime fault at the root has a different scope.

The [streaming decoder](../projects/decoder) illustrates a boundary supplied by the caller. The [message receiver](../projects/recovery) derives a boundary from a status and a trusted epoch marker. [RFC 1982, §3.2](https://www.rfc-editor.org/rfc/rfc1982.html#section-3.2) leaves comparison at half the sequence space undefined. The example enters a hold state there. [RTP sequence validation](https://www.rfc-editor.org/rfc/rfc3550.html#appendix-A.1) illustrates how another protocol handles jumps and restart. [AUTOSAR E2E](https://www.autosar.org/fileadmin/standards/R25-11/FO/AUTOSAR_FO_PRS_E2EProtocol.pdf) distinguishes missing data, repeated frames and wrong sequence. These references motivate test cases. The program defines its own policy and makes no protocol conformance claim.

Control over state lifetime is only part of recovery. The [delivery proof](../projects/recovery/Link.lean.inc) uses explicit bounds on arrivals, wake-up and clock error. A sender can meet every deadline while an unbounded outage prevents any new output. No scheduling test at one node can exclude that behavior without a condition on the link.

## Comparing implementation strategies

| Design | Expressing an algorithm | Establishing a bound | Cost of review |
|---|---|---|---|
| General Rust or C language subset with a real-time annotation | Existing libraries and idioms | Must account for each selected library path, allocator, stack frame, system call and target instruction | Depends on a large front end, backend and execution environment |
| A synchronous equation language as the only interface | Concise for periodic feedback, awkward for local algorithms, indexed updates and early decisions | Acyclic graphs admit direct work and storage accounting | Small semantic core |
| Typed functions lowered to a bounded register program | Ordinary calls, local variables, fixed data structures and bounded loops | Expansion charges each iteration, conditional arm and contract. Timing uses the resulting program and an explicit processor model. | Two readers must agree on source meaning. The existing instruction semantics and binary proof can be reused. |

Clockwing takes the third approach. The old equation syntax remains useful for existing blocks and proofs. A real-time job binds a function to a release policy, a relative deadline and a fallback. A deployment chooses the clock, memory reservation and execution platform. No bus, device, timer or periodic thread is inherent in calling a function.

## Criteria for accepting an implementation

Use unrelated algorithms with different data layouts and release patterns. Test the same function without a deployment, with fixed releases and with irregular arrivals. Vary inputs that change branch outcomes, loop lengths at run time, static bounds, state updates, invalid arguments and overload. Compare to independent algorithms. Reject an unsound time or memory budget even if the ordinary test inputs still appear to work.

A source proof and a measured response distribution answer different questions. Verify exact finite properties with exhaustive tables or checked theorems where possible. Measure a physical deployment separately, document the service premise and attack it with adverse loads. An observed overrun refutes a proposed upper bound. An observed maximum does not establish one.
