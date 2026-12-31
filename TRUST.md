# Scope and trust boundaries

## What Lean checks

[Arithmetic.lean](Claims/Arithmetic.lean) proves two computations successful in the Aeneas `RustM` model. The tape computes with checked u128 operations. The Plonky3 path constructs two Montgomery elements, dispatches to the extracted scalar operator and calls `from_monty`. For every u32 input pair below the KoalaBear modulus, `canonical_agreement` proves equality of the resulting natural numbers and the canonical output bound. The witness-based `arithmetic_agrees` also applies to existing canonical Montgomery words representing the same inputs.

[Encoding.lean](Claims/Encoding.lean) proves the success and exact byte lists for the extracted Ziren loop, the specialized key encoder and the projected range encoder. The specifications use the Aeneas big-endian byte primitives. The key specification quantifies over every eight-word array, including arbitrary u32 values. The range specification quantifies over every pair of projected records and makes no monotonicity assumption.

[Recursion.lean](Claims/Recursion.lean) proves a necessary and sufficient condition for the 43 field assertions in the extracted `assert_complete` model. The result holds for all projected inputs and every KoalaBear flag. Zero disables the boundary checks, one enforces [`Complete`](Projects/Ziren/ZkmRecursionCircuit/Spec/Complete.lean), and every other value fails the Booleanity constraint.

The [audited claims](STATUS.md) depend only on `propext`, `Classical.choice` and `Quot.sound`. The audit checks dependencies of the registered declarations. It says nothing about unrelated declarations in upstream libraries. The meaning of the models depends on the Lean kernel, pinned libraries and the trusted components described in [upstream TRUST.md](https://github.com/Plonky3/Plonky3-lean/blob/9ca9e91f2ec518fe9f6b02a6e829d028196a1065/TRUST.md).

## Recursion builder extraction

The [inventory](Projects/Ziren/ZkmRecursionCircuit/modules.toml) distinguishes ten generated modules and eighteen reviewed models. Four generated modules retain [templates with source-derived fields](docs/recursion-ir.md#reproduction). For each reviewed model, the [checker](Projects/Ziren/ZkmRecursionCircuit/extractor/complete.py) verifies its SHA-256 digest and runs the registered source or trace check. A digest identifies the text under review. Correspondence between the Lean definitions and all possible Rust executions remains a separate obligation.

The [driver](Projects/Ziren/ZkmRecursionCircuit/extractor/rust/assert_complete.rs) includes the unmodified [Rust function](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src/machine/complete.rs#L19-L73) in a temporary copy of the pinned workspace. It uses the actual `Builder<InnerConfig>`, `RecursionProgramType::Compress` and `RecursionPublicValues` layout. Each of the 248 public slots receives a distinct symbolic register. The flag argument is independent of the public `is_complete` slot.

The [probe](Projects/Ziren/ZkmRecursionCircuit/extractor/probe.py) checks the source archive and Cargo lockfile. The driver exports 79 assignments and 43 comparisons before assembly. The [decoder](Projects/Ziren/ZkmRecursionCircuit/extractor/builder_ir.py) rejects unsupported instructions, unknown inputs and register redefinitions. The [IR semantics](Lib/BuilderIR.lean) relates symbolic and concrete execution. Lean replays the full completion trace and proves that it yields the comparisons used in the boundary theorem. The Rust build, register mapping and export from `DslIr` remain trusted. The [experiment report](docs/recursion-ir.md) gives the direct Hax results and the scope of the instruction proofs.

[Native tests](Projects/Ziren/ZkmRecursionCircuit/extractor/tests/assert_complete.rs) evaluate the original instructions over KoalaBear and isolate each assertion with a distinct failing case. They also exercise the inactive flag and both branches of the proof-of-work condition. The [mutation test](tools/negative.py) reverses the next-shard inequality in a temporary model and requires the completion proof to fail.

The [caller driver](Projects/Ziren/ZkmRecursionCircuit/extractor/rust/callers.rs) runs the pinned tails of [Normalize](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src/machine/core_jagged.rs#L544-L554) and [Compose](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src/machine/compress_jagged.rs#L669-L694) on symbolic registers. The [syntax pass](Projects/Ziren/ZkmRecursionCircuit/extractor/ir/src/tails.rs) selects each suffix from the completion assignment. A temporary probe records the actual arguments at the end of `assert_complete`. The [decoder](Projects/Ziren/ZkmRecursionCircuit/extractor/builder_ir.py) compares all 122 instructions with the standalone trace after register renaming. The driver checks register identity against the unique final `CircuitV2CommitPublicValues`, allowing only a literal zero for omitted fields. It runs both CPU cases and all four digest modes. The [model](Projects/Ziren/ZkmRecursionCircuit/Generated/Callers.lean) uses the native column map. The proof covers arbitrary values at the call boundary, independently of how the preceding fold computes them.

The driver extracts the [Shrink comparison](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src/machine/wrap.rs#L521-L524) from the builder. The Rust syntax pass recognizes the rejecting comparison in `verify_compressed`, `verify_shrink`, `verify_shrink_with` and `verify_zk_compressed` as a direct test or a disjunct of a top-level rejection. These comparisons describe only the completion test. The pass assumes the checked branch is reached and the identifiers refer to the intended values. The [root theorem](Claims/Recursion.lean) assumes the consumer sees the committed flag. The recursion AIR binds digest slots, and the root digest excludes the completion flag. Binding across proofs, compilation and full verifier acceptance require separate arguments.

Negative controls change a retained slot, the Shrink guard and the Compose flag argument independently. Each must invalidate the corresponding Lean theorem. The [source tests](Projects/Ziren/ZkmRecursionCircuit/extractor/check_ir.py) also move the Shrink guard to a different field and remove the completion disjunct from the compact verifier.

### Shrink public values

The [Shrink driver](Projects/Ziren/ZkmRecursionCircuit/extractor/rust/shrink.rs) runs the [public-value tail](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src/machine/wrap.rs#L521-L576) with symbolic registers. It exercises four digest modes with and without a key root, using both settings of the inner commit switch. It checks the guard, key and digest comparisons, commit registers and trailing zero. The full cross product includes combinations that the host does not select. The model begins after shard verification and assumes the supplied key root when present. Child proof verification, selection of the trusted key root and host dispatch require separate proofs.

The driver recognizes an initially zero 16-lane sponge with up to eight input lanes per permutation and checks the register flow of untouched lanes. It records the ordered input slots and checks all eight output registers. This recognition and the mapping of the digest and key slots are trusted. Lean treats the hash as an arbitrary function of the recorded words. The [Shrink proof](Projects/Ziren/ZkmRecursionCircuit/Proofs/Shrink.lean) establishes the mode-specific input and output conditions independently of hash security.

`compose_shrink` assumes the Compose digest was computed as extracted and that the consumer received the eight committed digest elements. Its binding premise applies only to the two 240-element inputs in that execution. The proof derives equality of all 248 fields before applying the root theorem. This argument excludes a child authenticated solely by the root digest, which omits the completion flag. The proof gives no probability bound. Negative controls change the child hash span, key offset and published statement.

### Compose fold

A [Rust syntax pass](Projects/Ziren/ZkmRecursionCircuit/extractor/ir/src/main.rs) selects the loop and its interface. The [driver](Projects/Ziren/ZkmRecursionCircuit/extractor/rust/fold.rs) runs the pinned initialization and [fold](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src/machine/compress_jagged.rs#L394-L672) with three fresh child rows at the interface after shard verification. It snapshots the accumulator using the original output assignments. The first iteration initializes the state. The next two iterations must yield identical symbolic transitions after renaming registers. The [translator](Projects/Ziren/ZkmRecursionCircuit/extractor/fold.py) groups vector and Cartesian checks only after comparing every instance. The independent probe also checks one, two and five children. Source correspondence relies on the syntax pass, field layout, grouping, expression translation and the pinned loop branching on the first iteration alone. Register replay in Lean currently covers completion. Compose uses the grouped expressions.

The trace recognizes bit decompositions by replaying the pinned builder and comparing instruction operands. The [range proofs](Projects/Ziren/ZkmRecursionCircuit/Proofs/Bounds.lean) justify interpreting the two gadgets as bounded natural representations. The [inductive proof](Projects/Ziren/ZkmRecursionCircuit/Proofs/Compose.lean) covers arbitrary list length in the resulting model. Negative controls change the program counter comparison, global sum and first execution flag.

`compress_shrink` starts from the child public rows and the successful fold. It derives the emitted reduce digest and original completion flag, using the same transport and binding premises as `compose_shrink`. Interpreting a row as a valid VM segment still requires child proof verification and the base case.

### Shard numbers and lookup counts

The [driver](Projects/Ziren/ZkmRecursionCircuit/extractor/rust/bounds.rs) records every arithmetic comparison emitted by the pinned decomposition builder. The [checker](Projects/Ziren/ZkmRecursionCircuit/extractor/bounds.py) recognizes the 21-bit slack check and the 31-bit decomposition with 15 high bits fixed to zero. It checks each coefficient and comparison, including the product of the seven highest bits. The model groups Boolean constraints, represents the sum by a running weight and removes neutral elements. This grouping is trusted. The Lean proof constructs witnesses in one direction and decodes every satisfying witness in the other.

`compose_units` uses the KoalaBear modulus to prove that the parent count is the natural sum of all child counts and is at most 2,080,768. It assumes this bound for each child. Establishing the bound at the leaves and connecting the count to lookup multiplicities require separate proofs.

### Verification key paths

The [key driver](Projects/Ziren/ZkmRecursionCircuit/extractor/rust/keys.rs) runs the pinned [batch verifier](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src/machine/vkey_proof.rs#L73-L90) for Compose and Shrink with both comparison settings and depths 0, 1, 3 and 7. It checks selector wiring, sibling order, compression inputs, output limbs and final comparisons. The [extractor](Projects/Ziren/ZkmRecursionCircuit/extractor/complete.py) reads both [Select equations](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/core/src/chips/select.rs#L235-L242) and checks the loop order before instantiating the [model](Projects/Ziren/ZkmRecursionCircuit/extractor/rust/KeyPaths.lean.in). Generalizing the traced loop and identifying the hash operation are trusted steps.

The [proof](Projects/Ziren/ZkmRecursionCircuit/Proofs/KeyPaths.lean) quantifies over all path depths and batch sizes with Boolean directions, matching index and sibling counts, and equal numbers of paths, leaf values and expected digests. It treats pair compression as a function. When comparisons are disabled the theorem concerns the supplied leaves. When enabled it also covers each expected key digest. The theorem leaves witness shape, direction bit validity, key hashing and trust in the supplied root as interface obligations. It makes no claim about uniqueness of openings.

### Program composition

The [program driver](Projects/Ziren/ZkmRecursionCircuit/extractor/rust/programs.rs) exercises the original [key hash and observation code](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src/types.rs#L41-L74), both caller observation loops and the [shard prologue](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src/shard.rs#L215-L242). A temporary probe records registers entering the duplex challenger. Native tests use public prefix lengths 0, 8 and 248 and no chip metadata. The model stops the transcript at the main commitment. Key agreement assumes one eight-element commitment root and the same hash function.

The [orchestration model](Projects/Ziren/ZkmRecursionCircuit/extractor/rust/Programs.lean.in) is a reviewed translation of the call sites. The [extractor](Projects/Ziren/ZkmRecursionCircuit/extractor/complete.py) checks source markers and reads the host's native, compact and ZK compression mode selections. The translation trusts the correspondence of the key, proof and public row across parallel verification, assembly of the proof variable and the ordered fold. The native probe does not execute the full program. The fixed-key ZK path uses a separate child predicate.

[`linked_programs`](Claims/Programs.lean) quantifies over the two child verifiers and their proof types. It proves results about the program logic given successful child calls. It does not prove LogUp, zerocheck, WHIR, the rest of the transcript, compilation, recursion AIR or the soundness of a child proof. Each remains a separate obligation. The negative controls change the key encoding, observation order and compact mode.

### Duplex challenger

The [native driver](Projects/Ziren/ZkmRecursionCircuit/extractor/rust/duplex.rs) traces both scalar transitions of the [recursion challenger](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src/challenger.rs#L113-L129) for all 16 reachable buffer shapes. It checks overwrite order, zero padding, length addition, permutation wiring, output order and buffer updates. The extractor checks the Cargo lockfile and the [pinned Plonky3 fork](https://github.com/ProjectZKM/Plonky3/blob/5ccd557f5f1a21f5a4c4b0bad83da8729ba2f091/challenger/src/duplex_challenger.rs#L86-L112) against the expected operations. The circuit translation and the independent [host model](Projects/Ziren/ZkmRecursionCircuit/Spec/Duplex.lean) are reviewed manually.

The [proof](Projects/Ziren/ZkmRecursionCircuit/Proofs/Duplex.lean) relates a stack of buffered outputs to a list in sampling order. It quantifies over arbitrary scalar request sequences and a shared permutation. Correctness of the permutation, extension conversion, bit sampling, proof-of-work checks and the request sequence emitted by each verifier require separate arguments.

### Ordinary LogUp leaves

The [driver](Projects/Ziren/ZkmRecursionCircuit/extractor/rust/leaves.rs) runs the no-op public-values folder and the [leaf adjustment](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src/logup_gkr.rs#L425-L444) for both signs at dimensions 1, 3 and 5. The [source checks](Projects/Ziren/ZkmRecursionCircuit/extractor/logup.py) identify the ordinary Compress and Shrink calls with no global challenge. The [translation](Projects/Ziren/ZkmRecursionCircuit/Model/Leaves.lean) models the split, degree lengths, row checks, padding, evaluation and final assertions by inspection.

The [theorem](Projects/Ziren/ZkmRecursionCircuit/Proofs/Leaves.lean) starts at an ordered list of interaction evaluations on actual and all-zero rows. It derives enough space for every interaction from the table check, and the dimension of the split from the layer count. Chip enumeration, opening shapes, evaluation of the interaction expressions, transcript binding, grinding and the masked verifier are outside this theorem. Degree comparison assumes Boolean words for its discrete interpretation. The polynomial identity holds on arbitrary equal-length inputs.

### LogUp circuit output

The [driver](Projects/Ziren/ZkmRecursionCircuit/extractor/rust/top.rs) executes the [output checks](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src/logup_gkr.rs#L549-L590) on two, four and eight symbolic entries. Global flags come from the chip list in production and are explicit in the probe. The [checker](Projects/Ziren/ZkmRecursionCircuit/extractor/logup.py) matches all denominators, the local and global accumulators, the observation sequence and both dense evaluations. The [translation](Projects/Ziren/ZkmRecursionCircuit/Model/Table.lean) is reviewed manually.

The [proof](Projects/Ziren/ZkmRecursionCircuit/Proofs/Table.lean) relates the iterative weights to the Boolean hypercube basis with the first coordinate controlling the least significant bit. It derives the width and both balances from the circuit checks and connects the resulting evaluations to the layer theorem. Dimensions use natural numbers, assuming host shifts and allocations succeed. The public interaction digest, flags, challenges and leaf state are parameters.

### LogUp-GKR layers

The [driver](Projects/Ziren/ZkmRecursionCircuit/extractor/rust/logup.rs) runs the [pinned loop](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src/logup_gkr.rs#L592-L632) on symbolic incoming evaluations. The [trace checker](Projects/Ziren/ZkmRecursionCircuit/extractor/logup.py) compares arithmetic, assertions, observations, samples and point insertion at dimensions 1, 2 and 4 for both programs. The [translation](Projects/Ziren/ZkmRecursionCircuit/Model/Logup.lean) generalizes the observed transition by inspection. Native probes cover representative dimensions and cubic messages. They do not certify the translation for all shapes.

The [proof](Projects/Ziren/ZkmRecursionCircuit/Proofs/Logup.lean) uses the partial sumcheck theorem and induction on layers. It includes the empty stack, the equality polynomial and coordinate insertion. Challenges and the initial evaluations are inputs. The ordinary leaf theorem connects these equations to interaction evaluations. Transcript binding remains open.

### WHIR queries

The [query model](Projects/Ziren/ZkmRecursionCircuit/Model/Query.lean) groups a flat opening buffer by sampled index. The [proof](Projects/Ziren/ZkmRecursionCircuit/Proofs/Query.lean) derives the position `i × stride + j` and exact consumption of the buffer. It relates direction bits, path roots and folded evaluations to the final polynomial comparison. Index bits are Boolean, in least-significant-first order. The initial nonfinal branch checks the row width. In the final initial branch, the source zip truncates longer rows and leaves missing contributions at zero.

The [helper probe](Projects/Ziren/ZkmRecursionCircuit/extractor/rust/query.rs) checks the emitted registers of [exponentiation and Merkle binding](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src/whir_circuit.rs#L347-L383) at five depths and five input widths for each program. The [round probe](Projects/Ziren/ZkmRecursionCircuit/extractor/rust/query_rounds.rs) runs the [pinned verifier](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src/whir_circuit.rs#L430-L737) with folding schedules `[2]` and `[2, 1, 2]` for Compress and Shrink. It checks the order of the sampled bits, the leaf hash inputs, sibling selection, commitment registers and data dependencies of the final equality. The witness fixtures determine shapes only.

The Lean equivalence takes the sampled bits, challenges, generator, field embedding, limb encoding and hash functions as inputs. General correspondence of the parallel builder with the ordered groups and coordinate-wise stripe sums remains an assumption. Root equality alone establishes no cryptographic binding. The challenge values must still be related to the transcript.

### WHIR arithmetic

The [probe](Projects/Ziren/ZkmRecursionCircuit/extractor/rust/whir.rs) runs the [monomial evaluator](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src/whir_circuit.rs#L394-L426) and the arithmetic of [batching and folding](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src/whir_circuit.rs#L470-L519) in both programs. It traces dimensions zero through three with an empty intermediate batch. The translator checks the [terminal accumulation](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src/whir_circuit.rs#L705-L736) against source patterns.

The [proof](Projects/Ziren/ZkmRecursionCircuit/Proofs/Whir.lean) derives consecutive powers, the two-point sum equation, the challenge update and the contribution of every terminal term. It assumes valid slice dimensions, a well-shaped final polynomial, and supplied challenges and terms. The round composition below supplies the terms and relates authenticated queries to the terminal equation.

### WHIR rounds

The [extractor](Projects/Ziren/ZkmRecursionCircuit/extractor/ir/src/bin/whir_mix.rs) parses the two [contribution loops](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src/whir_circuit.rs#L614-L632). It translates the claim, coefficient, basis and loop order. The input pairs represent the results of the Rust iterators, including zip truncation. The translation assumes that symbolic extension arithmetic and builder evaluation implement the indicated field operations. The source controls change one multiplication and reject an unsupported operation.

The [composition](Composition/Ziren/Whir.lean) is a hand-written model of the schedule. Induction relates the consumed prefix of challenges to the remaining folds for any number of nonfinal rounds. Queries use the preceding commitment. The [mixing proof](Projects/Ziren/ZkmRecursionCircuit/Proofs/Mixing.lean) gives consecutive powers across both sets of answers. The last round checks the final polynomial and the accumulated terminal equation.

The layout predicate checks the total dimension and final polynomial length. The domain generator, general correspondence of the Rust control flow, hash binding, backend semantics and protocol soundness remain external.

### WHIR transcript

The [extractor](Projects/Ziren/ZkmRecursionCircuit/extractor/ir/src/bin/whir_events.rs) reads the order of challenger calls in five phases of the [pinned verifier](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8a/crates/recursion/circuit/src/whir_circuit.rs#L463-L653). It checks Rust syntax before macro expansion and type checking. The [proof](Projects/Ziren/ZkmRecursionCircuit/Proofs/Transcript.lean) interprets these instructions over a supplied schedule and compares them with an independent event list. The [composition](Composition/Ziren/Transcript.lean) relates the scalar requests to host duplex outputs and the exit state, using the same schedule for the opening equations.

The two executions share a permutation and the [scalar encoding](Projects/Ziren/ZkmRecursionCircuit/Spec/Transcript.lean). Discarding an extension sample consumes five scalar reads. A zero-width work check consumes nothing. The caller must connect the schedule, proof fields, bit widths, roots, dimensions and entry state to the actual proof and configuration. The five-limb encoding of extension values, canonical bit decomposition and challenger helpers still need source-level justification.

The [witness extractor](Projects/Ziren/ZkmRecursionCircuit/extractor/ir/src/bin/whir_events.rs) derives the initial index, both increments and the fallback bit width from the [folding loop](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src/whir_circuit.rs#L493-L542). The [indexed model](Projects/Ziren/ZkmRecursionCircuit/Proofs/Transcript.lean) uses one flat witness per message and one per nonterminal query phase. Even a zero-width step consumes an array element. The [proof](Claims/Transcript.lean) establishes agreement with prefix consumption for arbitrary array lengths. It permits trailing elements. The batch and final work checks use separate fields. The model assumes that the supplied widths and round sizes correspond to the verifier configuration and that cursor arithmetic fits in Rust `usize`.

### Ordinary shard openings

The [checker](Projects/Ziren/ZkmRecursionCircuit/extractor/complete.py) checks the [shard call](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src/shard.rs#L593-L612) and the [jagged guards](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src/recursive_jagged_pcs.rs#L290-L383). The [model](Projects/Ziren/ZkmRecursionCircuit/Spec/Opening.lean) represents each chip array twice, by chip and by commitment round. `InputsMatch` and `Grouped` identify these views and require cumulative cuts, aligned batches and nonempty rounds. These are representation restrictions. The layout offsets come from decoding the prefixes of the same opening. All arithmetic on areas is in the base field.

The [composition](Claims/Programs.lean) assumes a supported domain in every child, a primitive sixteenth root, ordered parallel collection, key comparisons, digest transport and binding for the linked rows. The domain requires a common positive prefix width, twice that many inner coordinates, room for the height bound in KoalaBear and regular Shrink denominators. The two stages have separate batch verifiers. Transcript derivation, AIR evaluation, WHIR verification and the relation of proof metadata to the machine configuration remain separate obligations.

### Stacked PCS opening

The [driver](Projects/Ziren/ZkmRecursionCircuit/extractor/rust/stack.rs) executes the [stacked verifier](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src/recursive_stacked_pcs.rs#L100-L171) with a recording batch verifier. It checks zero, one and multiple stripes for both programs, including short and extended points. It compares symbolic arithmetic, sample counts, forward order and the exact registers at the batch interface.

The [proof](Projects/Ziren/ZkmRecursionCircuit/Proofs/Stack.lean) derives the batch capacity and claim adjustment for arbitrary lengths. Only new stack coordinates contribute factors. Samples are inputs. The model assumes successful host arithmetic and generalizes the traced loops. The batch predicate carries the original commitments, stack point and unpadded batches.

### Inner jagged evaluation

The [translator](Projects/Ziren/ZkmRecursionCircuit/extractor/complete.py) extracts four coordinate orders from the [evaluator](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src/machine/compress_jagged.rs#L761-L941) and checks both adjacent-window loops, the path selector and the product assertion. The translation assumes that parallel collection preserves order, and that reusing an identical register vector in Shrink preserves its decoded value.

The [proof](Projects/Ziren/ZkmRecursionCircuit/Proofs/Inner.lean) permits any partition whose concatenation restores the input terms. The two halves have the common positive prefix width. The off-domain constraint is part of the equivalence. Compress checks the digits of each window. Shrink assumes regular denominators and derives no Booleanity from this calculation. The stacked opening is a predicate on the outer point and the expected evaluation.

### Jagged branching program

The [probe](Projects/Ziren/ZkmRecursionCircuit/extractor/rust/branch.rs) reads all 64 entries of the [compiled table](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src/jagged_eval_primitives.rs#L43-L85). The [extractor](Projects/Ziren/ZkmRecursionCircuit/extractor/complete.py) checks source patterns for the [layer computation](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src/jagged_eval_primitives.rs#L138-L201), zero extension, terminal state and branch order. The translation of the loops and the identification of the four coordinates remain trusted.

The [proof](Projects/Ziren/ZkmRecursionCircuit/Proofs/Branch.lean) compares every table entry with an arithmetic transition. It exchanges two finite sums to derive the weighted recurrence and verifies the low-digit order. The final equality assumes a primitive sixteenth root of unity and an off-domain first coordinate. The Rust caller requires a row point longer than four entries.

### Jagged prefix evaluation

The [probe](Projects/Ziren/ZkmRecursionCircuit/extractor/rust/prefix.rs) traces [Compress](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/compiler/src/circuit/builder.rs#L112-L145) and [Shrink](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src/jagged_eval_primitives.rs#L284-L318) on symbolic vectors of lengths 2, 4 and 10. It checks the accumulator seeds, the returned product and the register selected at the midpoint.

The [proof](Projects/Ziren/ZkmRecursionCircuit/Proofs/Prefix.lean) assumes that memory links the [chip transitions](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/core/src/chips/prefix_sum_checks.rs#L199-L232) in [execution order](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/core/src/runtime/mod.rs#L711-L740). For equal nonempty halves the midpoint is the MSB-first decoding of the first half in the base field. Shrink requires equal dimensions and a nonzero factor `2y − 1` at each point coordinate. Instruction lowering and memory consistency remain assumptions.

### Jagged geometry binding

The [driver](Projects/Ziren/ZkmRecursionCircuit/extractor/rust/binding.rs) executes the [commitment check](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src/shard.rs#L310-L357) with both inner hash implementations. It checks the inputs to every sponge permutation, the raw and geometry digest order, and all eight output comparisons on a single-block, empty and multi-block round.

The [proof](Projects/Ziren/ZkmRecursionCircuit/Proofs/Binding.lean) relates the paired loop to an indexed equation on all rounds with nonempty widths. Missing widths default to an empty vector. The area theorem uses one layout for both checks. It assumes that layout is supplied to both call sites. The hash and compression functions remain parameters. The outer BN254 configuration has a separate binding policy.

### Jagged PCS areas

The [driver](Projects/Ziren/ZkmRecursionCircuit/extractor/rust/area.rs) runs the [prefix scan](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src/recursive_jagged_pcs.rs#L330-L372) with symbolic heights, offsets and the final prefix. It checks two rounds with repeated heights, three padding columns and cumulative areas 16 and 40 for both programs.

The [model](Projects/Ziren/ZkmRecursionCircuit/Model/Area.lean) partitions the flat scan at the recorded round ends. This translation assumes aligned column widths, heights, padding, offsets and stripe counts, a nonempty first round and successful host shifts and additions. The [proof](Projects/Ziren/ZkmRecursionCircuit/Proofs/Area.lean) cancels the preceding committed area at each boundary. Field equality yields an integer equality only under the stated bounds on both areas. The source of the prefix bits requires a separate argument.

### Jagged PCS column reduction

The [driver](Projects/Ziren/ZkmRecursionCircuit/extractor/rust/reduction.rs) executes the [reverse insertion](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src/recursive_jagged_pcs.rs#L251-L273) and final product for both programs. It traces empty, single and multiple rounds including a zero-width round. The [translation](Projects/Ziren/ZkmRecursionCircuit/Model/Reduction.lean) assumes aligned rounds, cumulative insertion offsets, a matching column count and successful host arithmetic. One entry groups the claims of a round in source order and its padding count.

The [proof](Projects/Ziren/ZkmRecursionCircuit/Proofs/Reduction.lean) equates right-to-left insertion with concatenating padded rounds, including the final power-of-two resize. The outer sumcheck uses sampling order and the inner sumcheck uses reverse order. The point and expectation passed to the stacked verifier are explicit. The prefix evaluation, count and area checks, stacked verification and challenge generation remain separate obligations.

### Jagged PCS heights

The [probe](Projects/Ziren/ZkmRecursionCircuit/extractor/rust/bounds.rs) exposes two private [height guards](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src/recursive_jagged_pcs.rs#L398-L435) in a disposable checkout. The [checker](Projects/Ziren/ZkmRecursionCircuit/extractor/bounds.py) matches symbolic instructions at cube logarithms 1, 4, 16 and 24, and padding lengths zero through five, for both recursion programs. The translation uses the same bit decomposition as the Compose bounds.

The [proof](Projects/Ziren/ZkmRecursionCircuit/Proofs/Heights.lean) first characterizes counts over an arbitrary field. Interpreting the count as an integer uses a cube smaller than the KoalaBear modulus. The padding theorem assumes the cube size plus one is below that modulus. This excludes wraparound in the difference checks and gives a pairwise bound across the entire list. The round area and the number of padding columns are separate inputs.

### Ordinary shard composition

The [driver](Projects/Ziren/ZkmRecursionCircuit/extractor/rust/shard.rs) runs the [opening layout](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src/shard.rs#L277-L305) for three symbolic chips, both ordinary callers and both round counts. Their trace layout has no preceding round. The [translation](Projects/Ziren/ZkmRecursionCircuit/Model/Shard.lean) uses aligned chip arrays and shares the LogUp row with zerocheck. It sets each lookup degree and sign from its enclosing chip and send or receive list. This mapping assumes that chip enumeration, widths, the full opening data, metadata and the evaluated lookups correspond to the pinned inputs.

The [proof](Projects/Ziren/ZkmRecursionCircuit/Proofs/Shard.lean) derives the preprocessed column selection from checked widths and connects both equations to the point and openings supplied to PCS. [`checked_programs`](Claims/Programs.lean) instantiates both ordinary child calls. Three predicates retain the remaining work on the transcript, AIR and interaction semantics, and PCS including geometry binding. They also account for any extra chip binding. This result does not instantiate the fixed-key masked child. The primitive-root, key alignment, transport and digest binding hypotheses remain explicit.

### Ordinary zerocheck

The [driver](Projects/Ziren/ZkmRecursionCircuit/extractor/rust/zero.rs) executes the pinned [chip aggregation](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src/zerocheck.rs#L444-L632) with three symbolic chips, with and without an additional claim. The [checker](Projects/Ziren/ZkmRecursionCircuit/extractor/zerocheck.py) verifies the powers, opening order, padding term and both folds for Compress and Shrink. The translation normalizes the two folds by field commutativity.

The [proof](Projects/Ziren/ZkmRecursionCircuit/Proofs/Zerocheck.lean) composes the partial sumcheck, interpolation and boundary results. It infers the low bits from the raw degree constraints and derives the local width bound from the maximum chip width. The full GKR opening batch retains the source zip limit. Inputs are aligned per chip, with the shard height fixed by the shared row, the AIR and padding evaluations, challenges and optional binding pair supplied externally. Chip dispatch, the computation of the optional binding, the masked path and transcript generation are separate obligations.

### Zerocheck skip interpolation

The [probe](Projects/Ziren/ZkmRecursionCircuit/extractor/rust/skip.rs) checks the [domain guard](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src/univariate_skip.rs#L12-L103) symbolically in both programs, verifies the order of the concrete root and compares three off-domain evaluations with the host. It exercises all sixteen digits below, on and above the boundary block. The [translation](Projects/Ziren/ZkmRecursionCircuit/Model/Skip.lean) models the adjacent-pair reduction by indexing the table at twice the index and its successor. The implementation uses a table of size sixteen and four Boolean low bits.

The [proof](Projects/Ziren/ZkmRecursionCircuit/Proofs/Skip.lean) derives the polynomial formula from the guard and a primitive sixteenth root. Its interpolation result assumes that 16 is invertible. The boundary theorem uses Boolean low bits and equal-length high coordinates. It is independent of challenge generation.

### Partial sumcheck

The [trace driver](Projects/Ziren/ZkmRecursionCircuit/extractor/rust/sumcheck.rs) runs the pinned [partial sumcheck and zerocheck skip verifiers](https://github.com/ProjectZKM/Ziren/blob/72bd054ca8af9a10e1ec6cf0308d4f8842c3b26e/crates/recursion/circuit/src/sumcheck.rs#L57-L180) with fresh extension registers. A recording challenger supplies an independent symbol at each sample and records the five observed limbs of each coefficient. The driver checks both Compress and Shrink. Local extension conversions are treated as primitive operations.

The [checker](Projects/Ziren/ZkmRecursionCircuit/extractor/sumcheck.py) checks the full equations for one round, three rounds in both orders and a 61-coefficient skip followed by two degree-four rounds. The [model](Projects/Ziren/ZkmRecursionCircuit/Model/Sumcheck.lean) generalizes these loops and groups each message with its sampled challenge. Matching shapes, handling nonempty ordinary proofs and translating the loops are trusted. The [proof](Projects/Ziren/ZkmRecursionCircuit/Proofs/Sumcheck.lean) covers arbitrary round counts in that model. It assumes a primitive sixteenth root of unity for the skip identity.

The statements concern the partial verifier's equalities at supplied sample values. They do not derive Fiat–Shamir challenges, enforce a general degree bound, connect the last evaluation to an opening proof or establish protocol soundness.

## Composition

The [tree theorem](Composition/README.md) assumes the Core and Normalize rows refine an execution step and takes a certificate for each child in the given order. It connects the unconditional coordinates of adjacent summaries. The root result needs the equality of stored digests and a binding implication for the particular pair of rows. The proof checks root words, digest mode and the completion guard. Deriving certificates from verifier acceptance requires the trusted key policy, backend refinement and protocol soundness.

## Hax extraction

[The source builder](tools/sources.py) checks SHA-256 digests, then selects pinned line ranges into four isolated `no_std` crate slices. Package names and Rust editions come from the checked Cargo manifests. The Metis aggregation slice depends on the DA slice. Ziren and Bitcoin retain their original `utils` and `binary_tape` module paths. It checks the three projects' `p3-field`, `p3-monty-31` and `p3-koala-bear` git sources and commits in their Cargo lockfiles. The [input manifest](sources.json) is the trust anchor. Changes to it require review of the new source, dependency revisions, line ranges and any adaptations.

|Boundary|Evidence|Remaining assumption|
|---|---|---|
|Project slices|The Ziren and Bitcoin slices retain the original functions. Native tests link both Metis crates in two versions, the unmodified function bodies with the full `sol!` declaration and Alloy `B256`, and the adapted pair used for extraction.|Moving the bodies into an isolated crate preserves their meaning under the relevant project features and imports.|
|DA and fixed bytes|The extraction retains the four u64 fields read by `range_word` and uses `[u8; 32]`. Rust tests check both forms against a shift-based oracle with the other fields defaulted in the full structure.|Projection and Alloy conversion preserve these values for all inputs. ABI serialization is outside the claim.|
|Key iteration|Aeneas build-41977a5 leaves the original mutable chunk iterator and `zip` as an external function. Only the extraction copy uses eight fixed slice writes. Rust tests compare both versions, the Ziren loop and an independent byte oracle.|Equivalence of the original iterator and the eight writes still needs a universal proof.|
|Scalar P3 arithmetic|For each hash-checked Plonky3 archive, the extractor compares 13 Montgomery and 5 KoalaBear declarations to the upstream Lean models. This includes the structures, constants, conversion and reduction functions, constructors and operators in [the list](tools/extract.py). Rust tests independently call the public canonical decoder.|The pinned generator layout, surrounding namespaces, imported definitions, trait resolution and scalar compilation configuration give the matched declarations the same meaning. The comparison covers only the selected text.|
|Toolchain|The check enforces the Plonky3-lean revision, Hax commit and Charon and Aeneas versions. The Hax modules are regenerated and compared after relocating Lean imports, adding the DA import to the aggregation module and normalizing final newlines. The generated assumption modules contain no external function definitions.|Rust, Hax, Charon, Aeneas, CoreModels, the upstream stubs and the model of primitive operations faithfully represent the executed code. The extraction build can resolve additional Cargo dependencies. The native test graphs use the committed lockfiles.|

The [native tests](tests/native.rs) exercise the same 10,036 canonical pairs across three operations, 10,003 keys and 10,003 ranges on each Plonky3 revision. The byte oracles use shifts independent of the Rust big-endian conversion routines. These finite checks provide evidence for the adaptations. The Lean theorems quantify over the inputs of the extracted models.

The [negative controls](tools/negative.py) shorten the Ziren loop, substitute the wrong Metis height field and replace Bitcoin multiplication with addition in temporary copies. Each mutation must produce a diagnostic inside the corresponding project theorem.

The scoped Plonky3 extraction starts from named functions and the parameter instance. The full trait graph includes recursive packed types beyond this check. The upstream extractor configuration leaves formatting opaque and excludes serde. The textual comparison skips source-location comments and reads the pinned generator's top-level declaration layout. It does not establish whole-crate equivalence.

Hax extraction targets `thumbv7em-none-eabi` to select portable scalar paths. On the reference run Charon used rustc's default sysroot after the optional Miri setup was unavailable. The native checks run on the host. Neither method proves equivalence to a specific compiled binary, optimized SIMD implementation or GPU kernel.

## BitVM

The [graph extractor](Projects/BitVMNode/BitvmGc/Graph/src/main.rs) resolves transaction roles and input indices. The [timelock extractor](Projects/BitVMNode/BitvmGc/Timelocks/src/main.rs) translates the validator and its helpers. Both trust Rust syntax resolution and the correspondence between their projected operations and the source. The [composition theorem](Claims/BitVM.lean) assumes preservation of outpoints, single spending, relative lock enforcement and explicit confirmation bounds. The [upstream checks](Projects/BitVMNode/BitvmGc/README.md#reproduction) exercise concrete constructors and finite models. The Lean argument uses neither TLC output nor test results as axioms.

## What remains open

* **Ziren** — AIR constraints, the interpretation of segments as VM executions, compilation and full verifier correctness remain open.
* **Metis** — the original iterator, macro expansion, ABI, aggregation and settlement logic remain outside the Lean proof.
* **Bitcoin** — the [live KoalaBear fragment](docs/bitcoin-tape.md) assumes valid wire origins, numerical semantics for the two guard gadgets and arithmetic correctness on canonical inputs. Gate equivalence, input-width inference, liveness, other instructions and the full verifier remain open.

The cross-project result supports reuse of the selected field lemmas and the Rust extraction workflow. It provides no end-to-end proof of any of the systems.

## Fleet

[Resource traces](Projects/ZkmFleet/README.md) assume serialized ledger updates, stable device identifiers, a valid initial ledger and accurate observations at the admission point. Adoption restores an existing assignment and needs independent evidence of ownership. For a single lease, the bridge observes process cleanup and the controller persists matching reports. These are separate events. The Lean statements assume the projected event correspondence. The finite recovery model assumes durable state survives restart and requires eventual connectivity and fair cleanup for progress.
