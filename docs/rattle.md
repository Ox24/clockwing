# What carries over from Rattle?

**Keep contracts beside functions and make the claims independently checkable.** Clockwing borrows this idea from Rattle. A function can be verified before an engineer selects a timing policy. An entry adds an obligation to return a result or fallback by a deadline under explicit host assumptions. A deployment explains how multiple entries share a processor.

Compare [Rattle's language guide](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/GUIDE.md) with [Clockwing's guide](functions.md) and [design criteria](models.md). The syntax, semantics and compilers are independent. In Clockwing, an [author's Lean proof](../programs/Channel.lean.inc) can also state a property of the exact source expansion outside the language.

This comparison refers to [Rattle revision 3237c14](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/README.md), including the [compiler](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/README.md), [AnTT](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/antt/README.md), the [backend refinement statement](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/compiler/backend/refinement/README.md) and the [threat model](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/THREAT_MODEL.md). It is a reading of that implementation and its stated guarantees. Clockwing has its own source, compiler, proofs and experiments.

## One contract, several meanings of “checked”

Rattle uses AnTT, a proof assistant based on Cartesian cubical type theory. A Rattle function can state what callers must establish and what follows if the function returns. The compiler constructs obligations over MIR, its intermediate representation. Routine proofs can come from automated checks. The user can also supply proof terms. The verified backend relates behaviors of the resulting executable to behaviors of that MIR under the stated machine assumptions. The source-to-MIR translation still matters. The [bootstrap notes](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/README.md#bootstrapping) also distinguish the backend source proof from trust in the compiler binary that actually runs.

Rattle's [threat model](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/THREAT_MODEL.md) explicitly sets time and memory use outside its guarantee. Even a total computation can miss a deadline if its processor is interrupted. A successful system call can precede physical actuation by several bus cycles.

| Question | Rattle approach | Clockwing approach |
|---|---|---|
| What does the program promise? | AnTT contracts on functions | Typed signatures, executable `requires` and `ensures`, separate activation, deadline, optional age and fallback |
| Where is the contract interpreted? | Formal MIR semantics | A separate Lean reader for source and profile, typed function and block expansion, register semantics and a restricted WebAssembly decoder |
| How is it checked? | AnTT checks generated or handwritten proofs | A small checker for bounded arithmetic and layout, a finite state explorer, Z3 queries and Lean proofs |
| What happens on a violated assumption? | The guarantee depends on the specified preconditions and environment | The host supplies metadata. A rejected transaction resets state and requests a complete fallback image. An optional [output guard](guard.md) can model a task that stops before handoff |
| How far does the proof reach? | Backend refinement under an x86/Linux model, subject to the stated exclusions | [A file-specific proof](origin.md) from source and profile to particular Wasm bytes in a closed model, plus [a conditional deployment proof](systems.md). A [separate symbolic validator](../validation/README.md) checks data semantics per direct module |
| How are delays treated? | An environmental concern outside the stated time guarantee | Explicit costs for wake-up, fixed work, instructions, publication, communication, phase and clock error |

The difference matters when reviewing a change. Suppose an engineer replaces a limiter with a function that always returns the lower bound. Its output remains in range. The second postcondition in [the limiter](../examples/limit.cw) requires an already valid request to pass through unchanged. It catches this otherwise plausible implementation. Now suppose the arithmetic is correct but the host reads an axis sample one cycle late. The limiter proof cannot catch that. A generation and age check belongs at the snapshot boundary.

## Why Lean here?

The timing theory consists largely of integer intervals, endpoint witnesses, monotonicity and short inductions. Lean's standard library suffices. The compiler generates readable propositions, verifies concrete encodings by reduction and uses integer arithmetic tactics for the example obligations. Checking runs during development. A deployed task neither needs Lean installed nor invokes a solver.

| Candidate | Reason to use it | Reason to limit its role |
|---|---|---|
| AnTT | Natural fit for direct integration with Rattle contracts, its proof ecosystem and machine model | That machine model would still need separate real-time and I/O assumptions. The current task algebra uses little of the additional type theory |
| Lean 4 | Independent kernel checking of the general timing theorems, individual obligations and byte reconstruction | Automation can fail on nonlinear user contracts. Lean cannot supply timing bounds for an unmeasured runtime |
| Z3 | Fast counterexample search, including over large integer domains | Models can include unreachable old states. Check initialization separately and reject inconclusive answers |
| A dedicated checker | Good diagnostics, a small browser build, and exact finite search where the state space fits | It adds trusted code. Compare its outputs with independent proofs and enumerations |
| A new proof assistant | A specialized logic could be useful if existing provers cannot express the contracts | The current claims already fit Lean. Building and validating another proof kernel would add a large independent research problem |

A successful `verify FILE` checks every function, including unused helpers. For function programs, `verify FILE HOST` checks the deployed entry, including the direct guest. The [structural inspector](wasm.md) checks the syntax and paths of a direct Wasm file. A successful [`refine`](refinement.md) also checks the actual bytes, arithmetic, input updates, output values, fault precedence, transaction histories and joint path bounds. [The trust boundary](verification.md#trust-boundary) lists the remaining assumptions.

A successful [`attest`](origin.md) checks those claims against a supplied guest file. A separate reviewer uses the same formal definitions and a fixed proof instead of the compiler's proposal. A successful [`system --verify`](systems.md) adds service, per-stage completion and reservation checks on all tasks in a deployment. For sporadic arrivals, [`events --verify`](events.md) checks FIFO waiting, service and completion across arbitrary legal prefixes. These checks cover one closed WebAssembly model and a specified processor contract. A native executable, operating system and physical device still require their own evidence.

## Where the analogy stops

A module with exactly the predicted control paths could still compute the wrong value. An output that is correct and timely in guest memory could be published late. An output published on time could be unsafe for the plant. These are three separate review questions.

The [file theorem](../proofs/Clockwing/Artifact.lean) lets an engineer ask the Rattle-style question about the specific file that will run. If it is loaded from its initializer, which behaviors can it exhibit? A checked history preserves all declared ranges and outputs across arbitrary calls. A separate [transfer theorem](../proofs/Clockwing/Service.lean) connects a complete scan to the time reading and publication. There is no timing claim without host evidence. This proof targets our small stack interpreter. It stops before the official WebAssembly semantics and the machine implementation.

The [supplementary validator](../validation/README.md) compares each direct Wasm binary with an independent register interpretation, including signed arithmetic, byte layout, fault precedence, staging and reset. The [history theorem](../proofs/Trace.lean) explains why the corresponding conditions suffice for finite sequences of calls. The [Lean lowering](../proofs/Clockwing/Refinement.lean) now discharges those conditions independently of the solver. A formal connection from these models to the WebAssembly specification and a kernel-checked certificate for the solver results remain open. The [guard study](guard.md) checks an independent publisher in a synchronous circuit model. The next timing milestone requires a named processor, engine, scheduler and transport, with bounded handoff and independent observation. The [research paper](../output/pdf/clockwing.pdf) separates those milestones from the results available today.

## A concrete timed contract

In [Settle](../timed/settle.cw), `delay stable = present for 2000 within 3115` puts a lower observation threshold beside an upper handoff budget. The compiler emits 20 ordinary slots for this block. An independently written Lean template is checked against those slots. Its evaluated decision and updates are related to an abstract sampled timer, while the actual direct Wasm is checked separately against the controller words. A clocked runtime rejects observed violations of the admitted start or work budget. See the [derivation and assumptions](clock.md).

## A specification outside the compiler

A per-file proof can faithfully establish that a compiler implemented a mistaken mapping. The [Rank controller](../devices/rank.cw) therefore has an additional, independently written application contract. [The first part](../devices/Tracking.lean.inc) fixes the program's state update and its five logical bytes. [The second part](../devices/Ports.lean.inc) fixes their physical positions in a modeled register. Both refer to the same checked delivery file. A correct generic proof for a version with two addresses swapped fails this external contract.

The resulting `Tracking.device` theorem characterizes possible histories over finite accepted runs under explicit host, clock and register assumptions. We can change the hardware assumptions independently of the controller program. This separation is a practical reason to reuse Lean for the small mathematical checker while implementing the compiler and bounded kernel in Rust. See [the workflow and limits](domain.md#from-a-guest-file-to-five-physical-bits).
