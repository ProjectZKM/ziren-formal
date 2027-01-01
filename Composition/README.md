# Composition

A composition proof connects statements from several implementation modules. A boundary specifies its observations, the relation between them and any assumptions needed to transport a result. Public theorems are exported through [Claims](../Claims.lean).

## Ziren

The [segment model](Ziren/Segments.lean) defines a nonempty walk over a list of fragments. A point records the program counter, shard, program key, deferred digest, memory initialization and finalization indices, and global chain digest. These are precisely the coordinates connected by unconditional equality in the [adjacency rule](../Projects/Ziren/ZkmRecursionCircuit/Spec/Compose.lean). The execution shard index has a conditional rule and is excluded from the point.

1. [Core and Normalize](Ziren/Tree.lean) contribute one fragment per leaf. The [Normalize projection](Ziren/Normalize/README.md) proves the frontend correspondence for supplied Core observations. Core validity and the origin of the observations remain hypotheses.
2. Each internal node checks the Compress program with enabled key comparisons, aligned paths and an ordered sequence of child rows. The tree certificate supplies those children recursively. Its depth parameter is an upper bound, so siblings can have different depths.
3. [Root composition](Ziren/Root.lean) uses the linked program theorem, the digest binding premise for the two rows and the completion replay equivalence. It proves the walk, completion flag, preserved public words, output digest and consistency of each completion guard with the recorded instruction checks.
4. [Ordinary shards](Ziren/Jagged.lean) instantiate the top two program checks with the shard equations and opening interface. Internal nodes use the same Compress verifier. Supported shapes at the top, ordered opening batches and the root of unity are explicit inputs.
5. [WHIR rounds](Ziren/Whir.lean) instantiate the opening interface with a sequence of authenticated queries, mixed claims and a terminal equation. Each caller supplies its own transcript relation.
6. [WHIR transcript replay](Ziren/Transcript.lean) uses one schedule for the extracted sequence of challenger events and the opening checks. Its context fixes the proof data, configuration and initial state.
7. [WHIR callers](Ziren/Caller.lean) derive that context from a configuration indexed by stack height, one proof per opening and the preceding challenger requests.
8. [Challenger helpers](Ziren/Encoded.lean) replace the abstract limb and bit encoding in that context with the constraints of each helper call.
9. [Child transcripts](Ziren/Child.lean) run each child from its key through LogUp, zerocheck and the jagged reduction, and start its WHIR check in the resulting state.
10. [Witness streams](Ziren/Stream.lean) supply that context with the proof recovered from an honestly written stream. The result is a correspondence for honest inputs. It adds no constraint on the hinted words.
11. [Constraint folding](Ziren/Constraints.lean) replaces the chip evaluations of an accepted child by the native folding of the extracted constraints of the recursion chips. That the program passes the outputs of its folder to the zerocheck equations is a premise. A second statement replaces the evaluations of any list of chips given by [checked tables](../TRUST.md#chips-of-the-core-and-wrap-machines), which covers the core machine.
12. [Lookup fractions](Ziren/Lookups.lean) replace the lookup evaluations of an accepted child by the native fractions of the extracted lookups of its chips, under the same kind of premise.

The conclusion concerns the designated public words and digest mode. It permits the row to change when Shrink rewrites its digest. The verifier guard checks a single coordinate. Full verifier acceptance, extraction of a certified tree from an accepted proof, authorization of the trusted root, VM trace validity and the full Normalize verifier, backend correctness and protocol soundness remain separate obligations.

Run `make check-composition` to build the exported results and test that reversing child order or using the wrong digest mode invalidates the corresponding proof. Run `make proof` for the axiom audit.

## BitVM

[Withdrawal settlement](BitVM/README.md) connects the transaction identifiers posted by the node to the input outpoints of Take1 and Take2 and to the Gateway completion writes. The [Take2](../Claims/Settlement.lean) and [Take1](../Claims/HappySettlement.lean) claims relate success to competing spends and response deadlines under SPV, finality and single-spending assumptions. The [disprove claims](../Claims/DisproveSettlement.lean) cover the third outcome, and the [Gateway claims](../Claims/Gateway.lean) bound payments and outcomes over arbitrary call sequences and shared peg-ins. Progress additionally requires a valid submission, inclusion and successful external calls.
