# KoalaBear operations in the Bitcoin tape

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

* The source slices, the recorder and rustc are trusted. The uniformity of the requests over all wirings and the correctness of the builder simplifications have finite tests and no Lean proof.
* The production translator is generic over `ValuedBuilder`. Its streaming builders are outside the check.
* The conjunction of the checks into the output bit comes from the tape extraction.
* Garbling, parsing, input-width inference, liveness, register allocation, other tape operations and the complete verifier remain open.

## Reproduction

With the [repository toolchain](../README.md), run the focused checks below. The repository-wide `make check` also regenerates the scalar Hax modules. The `make negative` target checks changes to the high-bit guard, the arithmetic dispatch and the recorded gates. The `make check-bitcoin` target compares both generated modules with the pinned source. It also alters five Rust fragments and requires the corresponding comparison in Lean to fail.

```sh
python3 Projects/BitcoinStarkVerifier/WhirGc/extractor/bitcoin.py
python3 Projects/BitcoinStarkVerifier/WhirGc/extractor/gates.py
make check-bitcoin
make proof
```
