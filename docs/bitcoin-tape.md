# The Bitcoin tape

The Bitcoin STARK verifier records its checks as a tape of operations and [translates](https://github.com/GOATNetwork/bitcoin-stark-verifier/blob/82a7b505b668038704ef90ddca1bed2191863d14/whir-gc/src/binary_tape.rs#L559) the tape into one Boolean circuit. The output bit of the circuit is the verdict. This page describes two results. [Formal.tape_translation](../Claims/Tape.lean) covers complete tapes with all sixteen operations. The later sections treat the KoalaBear operations on their own, which was the first step.

## Complete tapes

A [tape](../Projects/BitcoinStarkVerifier/WhirGc/Spec/Program.lean) is a list of operations. Each one reads earlier variables or literals and either fails or defines new 128-bit values. `Accepts` states that no operation fails. The [translator](../Projects/BitcoinStarkVerifier/WhirGc/Model/Translate.lean) follows the Rust function, including liveness, input widths, the omission of trivial checks and the order of the gates.

For every well-formed tape $T$, every input assignment $x$ and every assignment $v$ of the wires that satisfies the circuit,

```math
v(\mathrm{out}) = 1 \iff \mathrm{Accepts}\bigl(T,\ n \mapsto x_n \bmod 2^{w_n}\bigr).
```

Here $w_n$ is the inferred width of input $n$, which is the number of its circuit inputs. `Formal.tape_assignment` gives such an assignment for each $x$. `Formal.tape_circuit` shows that the gates and the output wire do not depend on $x$. A tape is well formed if operands name earlier variables and the limits asserted or presupposed by the translator hold. These limits are canonical KoalaBear literals, at most 16 operands of `FromBytes`, at most 128 of `Transpose` and enough slots for a `Blake3Slots` message.

### Builder

The pinned [circuit builders](https://github.com/GOATNetwork/bitvm-gc/blob/10083d4a63eb08a344dc40ee84bc11394b218a89/garbled-snark-verifier/src/circuits/sect233k1/builder.rs#L434-L496) return a constant or an operand instead of some requested gates. The [rules](../Projects/BitcoinStarkVerifier/WhirGc/Generated/Builder.lean) are recorded from `CircuitAdapter`, `Count`, `Eval`, `Plan` and `Streaming`, which agree on all 30 combinations of operation and operand class. `Formal.builder_request` proves that the returned wire carries the value of the requested gate in every satisfying assignment. `Formal.builder_gadget` extends this to a recorded gadget on arbitrary host wires. `Formal.builder_evaluation` shows that a circuit has exactly one satisfying assignment on its wires for the given input bits.

`Formal.output_conjunction` proves that folding checks into the output wire yields the conjunction of the old output and all new checks.

### Operations

`Formal.tape_operation` treats each operation on any wires that carry its operands. The new checks are all one exactly when the operation succeeds, and then the new variables carry its results.

| Operation | Meaning | Evidence for the gates |
|---|---|---|
| `Input` | The low $w_n$ bits of input $n$ | Input wires, zero padding |
| `Add` | XOR, addition in $\mathbb F_{2^{128}}$ | Lean model |
| `Mul`, `Square` | Product and square in $\mathbb F_{2^{128}}$ | Recorded gates, all inputs |
| `Inv` | Inverse, fails on zero | Recorded call chain of the two gadgets above |
| `AssertEq`, `AssertNonZero` | Fails unless equal, or on zero | Lean model |
| `ToBytes`, `FromBytes`, `ByteBits` | Little-endian split and join, operands below 256 | Wiring and range checks |
| `Transpose` | Bit matrix read by column | Wiring |
| `Select` | One of two values, selector below 2 | Lean model |
| `Blake3`, `Blake3Slots` | Digest of the bytes, zero padding after the message | Recorded mixing gates and schedule |
| `MerkleNode` | Digest of two pairs in the order given by a bit | As above, with a multiplexer |
| `Kb` | KoalaBear Add, Sub and Mul on canonical operands | Recorded gates, see below |

The field is the [Wiedemann tower](../Projects/BitcoinStarkVerifier/WhirGc/Spec/Tower.lean) that Plonky3 uses. Level $k+1$ adjoins a root of $X^2+\alpha_kX+1$, where $\alpha_k$ is the root adjoined before. Lean proves that each polynomial is irreducible, so the top level is a field with $2^{128}$ elements. The operations therefore need no assumption about the field.

The [hash specification](../Projects/BitcoinStarkVerifier/WhirGc/Spec/Blake3.lean) follows the Blake3 paper with its compression function, chunk chain and binary tree. `Formal.blake3_circuit` holds for messages of every length. It includes a proof that the chaining-value stack of the reference implementation evaluates the tree. `Formal.blake3_vectors` checks three published test vectors in the Lean kernel. The circuit result concerns the function computed. It makes no statement about collision resistance.

### Liveness and widths

`Formal.tape_liveness` shows that dead operations and unread inputs do not affect the verdict. `Formal.tape_widths` shows that an accepted run loses no input bit, under one condition. The byte inference marks both data operands of a selection whose output must be a byte, although the run only constrains the selected one. The condition requires a byte on both sides of these selections. `Formal.tape_completeness` concludes that the circuit accepts such a run.

The condition is necessary. The last example in [Tape.lean](../Claims/Tape.lean) has an accepted run whose first input is 300. The selection does not take it, and the circuit has only eight wires for it. This affects which honest proofs have a circuit and leaves soundness intact. Upstream states the rule in the [module description](https://github.com/GOATNetwork/bitcoin-stark-verifier/blob/82a7b505b668038704ef90ddca1bed2191863d14/whir-gc/src/binary_tape.rs#L30-L37) and asserts that the recorded honest value is a byte, so translation stops instead of dropping bits.

### Correspondence with the source

The theorems concern the Lean translator with recorded gadgets. Two comparisons connect it with the Rust function.

* The [recorder](../Projects/BitcoinStarkVerifier/WhirGc/extractor/translate.rs) compiles the pinned `translate` with its analyses and the pinned builder. Stand-ins replace the large gadgets and log each argument and result wire. For 32 tapes `Formal.translator_cases` proves that the Lean translator emits the same number of rows, the same fingerprint and the same output wire. The tapes cover every operation, operand source and inference rule. A fingerprint consists of two polynomial hashes of all rows.
* `make check-bitcoin` evaluates the Lean translator on 200 pseudorandom tapes and 14 hash lengths up to 7000 bytes. It also compares the 32 circuits with all original gadgets, 958848 rows in total. These are tests in the Lean interpreter.

The [inventory](../Projects/BitcoinStarkVerifier/WhirGc/modules.toml) registers each file of the component's `Generated` and `Model` directories. Recorders reproduce the generated modules byte for byte. The five hand-written [models](../Projects/BitcoinStarkVerifier/WhirGc/Model) of Rust code are the builder, the small gadgets, the hasher, the assembled library and the translator. Each has a digest of the reviewed text, a digest of the Rust ranges it follows and one of the two comparisons above in its interpreter form. The [specifications](../Projects/BitcoinStarkVerifier/WhirGc/Spec) of the tower, Blake3 and the tape operations are independent of the circuit.

Agreement on all other tapes rests on these tests and on inspection. The same holds for the uniformity of the recorded gadgets over all wirings.

The remaining limits of the tape result are as follows.

* The meaning of the operations is transcribed from the documentation of the translator and the [`run` function](https://github.com/ProjectZKM/Ziren/blob/80af2779c17d4aa40ba2cafdea21734812892b4e/crates/binary-recursion/src/tape.rs#L353) of the recorder in Ziren. Tape versions 1 and 3 have no counterpart there. The tower basis follows the documentation of `tower.rs`. Upstream tests compare that module with Plonky3, and this repository does not repeat the comparison.
* The translator creates separate circuit inputs if a tape reads one input twice. The theorem gives both groups the same bits. Ziren numbers each read of the proof once, and Lean does not check this for a given tape.
* The parser, the release of wires after their last use, value checking, gate counts and early termination are outside the model. Reuse of wire slots by `Streaming` and garbling are open.
* No recorded tape of the complete verifier is part of the check. That the tape expresses the STARK verifier remains open.

## KoalaBear operations

The [translator](https://github.com/GOATNetwork/bitcoin-stark-verifier/blob/82a7b505b668038704ef90ddca1bed2191863d14/whir-gc/src/binary_tape.rs#L771-L806) builds a Boolean circuit for each live `TOp::Kb`. It calls the [KoalaBear gadgets](https://github.com/GOATNetwork/bitcoin-stark-verifier/blob/82a7b505b668038704ef90ddca1bed2191863d14/whir-gc/src/koala.rs#L280-L358). The [Hax extraction](../Projects/BitcoinStarkVerifier/WhirGc/Generated/Funs.lean) of `KbOp::apply` serves as the scalar reference. Its direct callers in this revision are [upstream tests](https://github.com/GOATNetwork/bitcoin-stark-verifier/blob/82a7b505b668038704ef90ddca1bed2191863d14/whir-gc/tests/koalabear_ops.rs#L80-L85).

## Model and results

A [trace](../Projects/BitcoinStarkVerifier/WhirGc/Tape.lean) consists of live KoalaBear instructions with their operand and output words. Each variable read must resolve to a previous register. Each step appends one result and requires every emitted check to hold. A word denotes the unsigned integer on 128 little-endian wires. Let $p = 2^{31}-2^{24}+1$.

| Word origin | Required at entry | Emitted checks |
|---|---|---|
| Literal | The host assertion establishes $v < p$. | None |
| Full register | Any 128-bit value | Upper 97 bits zero and low 31 bits below $p$ |
| Narrow register | Upper 97 bits wired to zero | Low 31 bits below $p$ |
| Prior KoalaBear result | Canonicality from an earlier step | None |

[Formal.tape_operands](../Claims/Bitcoin.lean) proves that under these origin invariants the extracted checks accept exactly when both operands lie below $p$. A 31-bit input may still exceed the canonical range. These bounds concern the encoded wires after input-width selection. They impose no bound on bits discarded before encoding.

[Formal.tape_execution](../Claims/Bitcoin.lean) applies to traces of arbitrary length. Given valid initial registers and the arithmetic contract, every accepted step consumes canonical operands, records a canonical result and agrees with both the scalar Rust computation and the decoded Plonky3 operation. The [induction](../Projects/BitcoinStarkVerifier/WhirGc/Proofs/Tape.lean) establishes the invariant for subsequent reads, including repeated use of a result.

## Gate-level results

The [recorder](../Projects/BitcoinStarkVerifier/WhirGc/extractor/gates.rs) runs the pinned gadgets on a builder that gives each requested gate a fresh wire. The [gate lists](../Projects/BitcoinStarkVerifier/WhirGc/Generated/Gates.lean) hold every request in order.

| Gadget | Inputs | Gates | Proved for |
|---|---|---|---|
| Zero test | 97 | 97 | All inputs |
| Canonicality test | 31 | 85 | All 31-bit inputs |
| Add | 62 | 365 | Canonical operands |
| Sub | 62 | 474 | Canonical operands |
| Mul | 62 | 14277 | All 31-bit operands |

[Formal.zero_gates, canonical_gates, add_gates, sub_gates and mul_gates](../Claims/Gates.lean) quantify over every assignment that satisfies all gates of a list. They cover a gadget inside a larger circuit. Let $m$ map the wires of the list to host wires and let $a$ assign the host wires. When each requested gate holds on the host, $a \circ m$ satisfies the list. The map may send different wires to one host wire or to a constant. `Formal.gates_exist` shows that evaluation gives such an assignment for each pair of 31-bit operands.

`Formal.gates_implement` proves the arithmetic contract `Implements` for the evaluated lists. `Formal.tape_gates` applies it to `tape_execution`. In this statement the recorded gates also decide each operand check, so neither the contract nor the numerical reading of the checks is an assumption.

The [proof](../Projects/BitcoinStarkVerifier/WhirGc/Proofs/Gates.lean) defines readers with the recursive structure of the Rust generators. It covers ripple carries, carry-save compression, the folding of $2^{31+k}$ into $2^{24+k}-2^k$ and the conditional subtractions. A reader fails at the first gate that differs from the expected request. The specifications of the word operations hold for all widths. The Lean kernel then runs each reader on the complete recorded list. The final theorems mention only the recorded data, so an error in a reader cannot weaken them.

## Evidence and assumptions

The [extractor](../Projects/BitcoinStarkVerifier/WhirGc/extractor/bitcoin.py) compiles the pinned operand macro, match arm and check conjunction with the original Boolean gadgets. Its [builder](../Projects/BitcoinStarkVerifier/WhirGc/extractor/bitcoin.rs) records checks reachable from the output bit, verifies the low operand wires and output padding, and records the arithmetic call and canonicality flag. Across 228 native cases it checks acceptance and compares accepted results with `KbOp::apply`. It requires a single [rule](../Projects/BitcoinStarkVerifier/WhirGc/Generated/Tape.lean) per operator and pair of word origins. Lean checks all 48 rules.

The source slices, builder instrumentation and generalization from representative wires to each origin are trusted. In `tape_operands` and `tape_execution` the upper-zero and low-canonical tests have their numerical meaning, and the arithmetic contract is a hypothesis. The gate-level results discharge both.

The link from the gate lists to the Rust source rests on the recorder. By inspection the gadgets never compare wire indices and only pass them to the `CircuitTrait` methods, so one symbolic run determines the requests for every wiring. The recorder tests this property. For 1170 cases it runs each gadget on distinct, reversed, constant, mixed and repeated wires with the `CircuitAdapter` methods of the [pinned circuit builder](https://github.com/GOATNetwork/bitvm-gc/blob/10083d4a63eb08a344dc40ee84bc11394b218a89/garbled-snark-verifier/src/circuits/sect233k1/builder.rs#L434-L496). It requires each request to be the image of its row under the wire map, evaluates the simplified host gates and compares each returned wire with its request.

The following remain trusted or open.

* The source slices, the recorder and rustc are trusted. The uniformity of the requests over all wirings has finite tests and no Lean proof.
* The traces of this section contain live KoalaBear operations only. Builder simplifications, the conjunction of the checks and all other operations are covered by [complete tapes](#complete-tapes), with the limits stated there.

## Reproduction

With the [repository toolchain](../README.md), run the focused checks below. The repository-wide `make check` also regenerates the scalar Hax modules. The `make negative` target checks changes to the high-bit guard, the arithmetic dispatch, the folding rules, the analyses and the recorded gates. The `make check-bitcoin` target compares all generated modules with the pinned source. It alters nine gadget fragments and requires the corresponding comparison in Lean to fail. It also alters fifteen fragments of the translator and requires a recorded circuit to change.

```sh
python3 Projects/BitcoinStarkVerifier/WhirGc/extractor/bitcoin.py
python3 Projects/BitcoinStarkVerifier/WhirGc/extractor/gates.py
python3 Projects/BitcoinStarkVerifier/WhirGc/extractor/builder.py
python3 Projects/BitcoinStarkVerifier/WhirGc/extractor/library.py
python3 Projects/BitcoinStarkVerifier/WhirGc/extractor/translate.py
python3 Projects/BitcoinStarkVerifier/WhirGc/extractor/test_tape_models.py
make check-bitcoin
make proof
```
