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

## Evidence and assumptions

The [extractor](../Projects/BitcoinStarkVerifier/WhirGc/extractor/bitcoin.py) compiles the pinned operand macro, match arm and check conjunction with the original Boolean gadgets. Its [builder](../Projects/BitcoinStarkVerifier/WhirGc/extractor/bitcoin.rs) records checks reachable from the output bit, verifies the low operand wires and output padding, and records the arithmetic call and canonicality flag. Across 228 native cases it checks acceptance and compares accepted results with `KbOp::apply`. It requires a single [rule](../Projects/BitcoinStarkVerifier/WhirGc/Generated/Tape.lean) per operator and pair of word origins. Lean checks all 48 rules.

The source slices, builder instrumentation and generalization from representative wires to each origin are trusted. Lean interprets the upper-zero and low-canonical tests by their numerical specifications. The arithmetic contract requires the three gadgets to implement the scalar operator on canonical inputs. The native cases exercise those contracts. Universal gate correctness, parsing, input-width inference, liveness, register allocation, other tape operations and the complete verifier remain open.

## Reproduction

With the [repository toolchain](../README.md), run the focused checks below. The repository-wide `make check` also regenerates the scalar Hax modules. The `make negative` target checks changes to the high-bit guard and arithmetic dispatch.

```sh
python3 Projects/BitcoinStarkVerifier/WhirGc/extractor/bitcoin.py
lake build +Claims.Bitcoin
make proof
```
