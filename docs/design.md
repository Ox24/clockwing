# Clockwing language architecture

[Language guide](functions.md) · [Design criteria](models.md) · [Verification](verification.md) · [Project proof](systems.md) · [Language paper](../output/pdf/clockwing-language.pdf)

A Clockwing function maps typed arguments and any private state to a result and new state. The body can use ordinary control flow. A separate `entry` selects an activation policy, deadline and fallback. A host profile supplies cost and memory bounds. A deployment adds shared processor service and either periodic reservations or a FIFO queue.

A library stops before the host boundary. The [mailbox](../projects/mailbox/) uses the same types, storage and operations as a library, a periodic job and an event handler. The timing claim changes with the deployment. The algorithm and its tests stay the same.

```text
program.cw   +   target.host       deployment.cws
     │                  │                  │
     └──── Rust compiler ┴───────────┐      │
             │                      │      │
     fixed register plan     import-free guests
             │                      │      │
    native Rust + adapters          │      │
                                    │      │
 Lean reads source + profile + same bytes + manifest
                   │
    typed behavior, faults, private state
                   │
    service, handoff, reservations or queue
```

## What the programmer controls

Use ordinary calls for stateless helpers. Give each persistent call a named `step` instance. Every instance owns distinct cells, even when two instances call the same definition. A complete entry has one transaction boundary. Its arguments are stable and each state update remains private until handoff.

The [Rust front end](../src/compiler/functions/) parses structured syntax into typed values and guarded statements. It expands a loop over a range into the smallest interval containing all positions allowed by its inferred endpoint bounds. A mask selects the current call's positions. The [range lemmas](../proofs/Iterations.lean) prove that removing comparisons known from the types preserves the order and multiplicity of the selected indices. A bounded `while` uses a declared limit and a final condition check. When control can leave an iteration early, a local flow value records whether execution proceeds, continues, breaks or returns. A return also stores the selected value. A break ends only the current loop. Guarded operations cannot demand a callee precondition on an untaken branch. The evaluator still pays for eager computation, including both branches. A failed exit check at the bound is a runtime fault and a proof obligation.

The compiler shares repeated literal loads inside one call frame. It never uses this optimization to share mutable state. In [the search program](../programs/search.cw), 35 such loads disappear. Charging the full 132 instructions would require 294 µs under [the example profile](../profiles/local.host). The resulting 97 instructions cost 224 µs including host allowances and meet the specified 250 µs deadline. The [independent reader](../proofs/Functions.lean) reconstructs the register plan and compares it with the proof instance. Its source semantics includes the flow transformation and the sharing rule. Equivalence to a separate high-level operational semantics remains open.

## Design plan and decisions

1. **Separate computation from activation.** A library has no clock. A timed entry describes one call, a period or a minimum arrival gap. Require a relative deadline and fallback. State the maximum age when freshness matters. Keep drivers, dynamic allocation, transport and scheduling outside the function.
2. **Compile into a finite instruction list.** Prove ranges conservatively in the front end, reject possible arithmetic faults and use eager selection. Charge both arms. Expose a secondary, finite reachability check with a hard exploration budget and a counterexample. A stopped search cannot certify an assertion.
3. **Make assumptions explicit.** Keep task source independent of the timing profile. Charge dispatch jitter, fixed work, an upper price per instruction and final handoff. Require a separate bound for communication. Compare requirements with deadlines and a workspace budget before loading.
4. **Separate evidence.** Mechanize the scheduling and transaction rules in Lean. Emit arithmetic obligations for each checked instance. Exercise the implementation against independent enumeration, malformed programs, a simulated process image and compiled Wasm. Validate target assumptions separately.
5. **Keep the host replaceable.** Provide a Rust/no_std target and an import-free Wasm example. The browser compiler may allocate. The fixed-memory task runs after compilation. A Linux container, PAC, bare-metal timer or preallocated audio callback can supply the same snapshot interface.
6. **Let another clock own the outputs.** A halted task cannot change the image that a driver is holding. The [output guard](guard.md) records one tagged result and publishes at a fixed offset. The independent clock continues through a missing release. A guard for a stopped computer must run elsewhere.
7. **Check the delivered controller.** Reconstruct a [closed WebAssembly module](refinement.md) in Lean from the plan, independently read the actual bytes and prove that both executions agree. Treat staging, error paths and byte transfers as part of the controller protocol. Preserve the split between preparation and handoff. The final time read must reserve enough time for the slowest publication, including reset and fallback.
8. **Separate private state.** Bind named values to ports in a fresh lexical frame. Expand each static instance with its own cells. A helper or block precondition becomes a caller obligation. The [Lean ownership theorem](../proofs/Isolation.lean) checks that distinct scopes never read or write the same cell.
9. **Read the original files again.** The compiler relocates a template graph. An independent [Lean reader](origin.md) elaborates the source via lexical frames, checks the host arithmetic and derives a theorem for the exact module. The trusted reader defines the source meaning for that theorem.
10. **Protect every release.** The [deployment proof](systems.md) composes guest execution with minimum processor service in sliding windows and disjoint reservations. The [event theorem](events.md) accounts for coincident releases and dispatch of each job. A hard deadline applies even when the response is a rejection. The endpoint is host handoff. A device update needs separate timing evidence.

## Alternatives considered

The [Rattle comparison](rattle.md) follows the reference toolchain from contracts to its machine model and explains why Clockwing divides proof work between a domain checker, Lean and Z3.

| Approach | What carries over | Decision |
|---|---|---|
| [Rattle](https://github.com/anthropics/rattle) and [AnTT](https://github.com/anthropics/rattle/tree/main/antt) | Explicit contracts, proof obligations over an intermediate representation and a named trust boundary. AnTT implements cubical type theory. Rattle describes verified lowering and trusts the source front end. | Timing and freshness need a host model even with correct machine code. Clockwing uses a finite register IR and a checked direct backend for a small Wasm model. The fixed reviewer checks the source, target profile and binary together. General machine semantics and processor costs remain external. |
| [Lustre](https://homepage.cs.uiowa.edu/~tinelli/classes/181/Fall23/Papers/Halb91.pdf), [Vélus](https://velus.inria.fr/) and [Giotto](https://ckirsch.github.io/publications/journals/ProcIEEE03-Giotto.pdf) | Synchronous state, checkable translation and time-triggered communication. | Use private state and staged publication. Periodic tasks can add explicit communication windows. Vélus provides a much stronger compiler proof. |
| [Ravenscar](https://www.adaic.org/resources/add_content/standards/05rm/html/AA-D-13-1.html), C and [embedded Rust](https://doc.rust-lang.org/stable/embedded-book/intro/no-std.html) | Restricted concurrency or a thin native runtime. | Rust offers slices and ownership without a required allocator. No user pointer arithmetic, locks, heap or recursion. C is a possible host through an adapter. A general Rust program alone offers no execution-time bound. |
| [Lean](https://lean-lang.org/) and a domain checker | Transparent integer proofs and fast local diagnostics. | Lean checks the abstract rules, arithmetic witnesses, state invariant and behavior of a concrete direct Wasm file offline. The domain checker handles names, layout, ranges and exhaustive scans. No proof search runs in the task. |
| [WASM-WCET](https://sys.cs.fau.de/publications/2026/seidler_26_rtas.pdf) | Target-specific analysis of Wasm execution. | Treat Wasm as a portable deployment option. Re-establish timing for each engine and target. Browser observations do not calibrate a target. |

## From a container architecture to a language test

[Tasci's dissertation](https://www.ub.uni-stuttgart.de/forschen-publizieren/stuttgarter-dissertationen/dissundhabil-listen/) separates hardware access (§6.3), timestamp and sequence supervision (§7.3.7–8), and global cyclic offsets with communication time (§8.1.4, p. 130). Section 9.2.2 reports hardware-dependent validation. Here one can change the delivery interval, relative clock error or task body separately and see which combinations lose a common phase. The experiments use invented profiles. No timing number is imported from the dissertation.

## From a handoff to a register

A local receipt records the host side of an exchange. The [device layer](domain.md) adds an arrival and a sampling instant, checks the complete interval between them and tracks which generation survives a loss. The compiler emits a separate Rust adapter and a device proof. The same layout drives the C ABI, browser experiments and a freestanding Cortex-M4 test. A [diagnostic controller](../devices/rank.cw) counts occurrences without waiting for acknowledgments. Its [application proof](../devices/Ports.lean.inc) checks the selected bits independently of the mapping. Changing real device policy, such as a timeout or output queue, requires a new model.

## Evidence still needed for a real deployment

Bound the actual executable, driver and runtime on the selected processor, including cache and shared-bus effects, interrupts, scheduler interference, clock synchronization loss, stack, power states and fault paths. Pin versions and deployment settings. Supply a bounded atomic snapshot and publication mechanism and an independent output watchdog. Establish the fallback and restart policy by application hazard analysis. A stalled processor cannot execute a fallback instruction. Trace tests can falsify assumptions but cannot turn observations into universal bounds.
