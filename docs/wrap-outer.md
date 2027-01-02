# Wrap and Outer Circuit

The last stage of the proof pipeline turns a recursion proof over KoalaBear into a Groth16 or PLONK proof over
BN254 that a contract can check. This page surveys that stage at Ziren revision
`bf38a7e3c4427674ecac294372bd715228900a91`, states what is proved about it and lists what is trusted.
The proved part is small. It covers the constraint backend, the arithmetic of the emulated base field, the packing
of two of the three public inputs and the equation of the Rust Groth16 verifier. The verifier of the wrap proof
inside the outer circuit is not proved.

## Pipeline

1. **Shrink.** [`shrink`](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/prover/src/wrap.rs#L158) verifies the Compress proof in a program of fixed
   shape and proves it over KoalaBear with the Shrink configuration.
2. **Wrap.** [`wrap_program`](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/prover/src/wrap.rs#L110-L129) builds a recursion program that verifies the
   Shrink proof with [`verify_wrap_jagged`](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/recursion/circuit/src/machine/wrap.rs#L82-L123), checks the
   path of the Shrink key in the allow-list and commits the root digest of the public values. It is compiled by the
   same `AsmCompiler` as the other recursion programs. [`wrap_bn254`](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/prover/src/wrap.rs#L215) proves it
   with the outer configuration `KoalaBearPoseidon2Outer`: the field is still KoalaBear with its quintic extension,
   but commitments and the challenger use Poseidon2 of width 3 over the scalar field of BN254.
3. **Outer circuit.** [`build_outer_circuit`](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/prover/src/build.rs#L246-L283) writes the verifier of the
   wrap proof as builder operations over `OuterConfig` (native field BN254, base field KoalaBear) with
   [`verify_wrap_jagged_core`](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/recursion/circuit/src/machine/wrap.rs#L126-L160).
   [`ConstraintCompiler::emit`](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/recursion/compiler/src/constraints/mod.rs#L74-L424) turns the operations
   into a list of opcodes, which is stored as `constraints.json`.
4. **gnark.** The Go circuit [`Define`](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/recursion/gnark-ffi/go/zkm/zkm.go#L96-L297) interprets the
   opcodes one by one over the gnark API. gnark compiles the result to R1CS for Groth16 or to PLONK gates, runs the
   setup and proves.
5. **Verification.** The [Solidity template](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/recursion/gnark-ffi/assets/ZKMVerifierGroth16.txt) and the
   Rust [`Groth16Verifier`](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/verifier/src/groth16/mod.rs#L84-L101) check the proof against three public
   inputs.

## Public inputs

The [gnark circuit](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/recursion/gnark-ffi/go/zkm/zkm.go#L32-L46) has three public inputs. The outer
circuit derives them from the public values of the wrap proof in
[`commit_recursion_public_values`](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/recursion/circuit/src/lib.rs#L783-L798), and the opcodes
`CommitVkeyHash`, `CommitCommittedValuesDigest` and `CommitVkRoot` assert equality with the inputs.

| Input | Source | Packing | Verifier side |
|---|---|---|---|
| `VkeyHash` | `zkm_vk_digest`, eight field elements | [`felts_to_bn254_var`](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/recursion/circuit/src/utils.rs#L8-L22): canonical values in base 2^31, first word most significant, below 2^248 | the caller's program key, read as a canonical scalar |
| `CommittedValuesDigest` | `committed_value_digest`, 32 byte-valued field elements | [`felt_bytes_to_bn254_var`](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/recursion/circuit/src/utils.rs#L25-L46): base 256 with the three high bits of the first byte dropped, below 2^253 | `sha256(publicValues)` under the mask `2^253 - 1` in [Solidity](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/recursion/gnark-ffi/assets/ZKMVerifierGroth16.txt#L41-L45) and [Rust](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/verifier/src/utils.rs#L7-L12) |
| `VkRoot` | `vk_root`, eight field elements | `felts_to_bn254_var` | the constant `VK_ROOT` of the contract and `VK_ROOT_BYTES` of the Rust verifier |

The host computes the same values with [`koalabears_to_bn254` and
`koalabear_bytes_to_bn254`](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/prover/src/utils.rs#L144-L167).

- [`outer_pack_words_injective`](../Claims/WrapOuter.lean): distinct digests of eight canonical field values give
  distinct scalars. Nothing is truncated, because 2^248 is below the scalar order.
- [`outer_pack_bytes`](../Claims/WrapOuter.lean): two digests of 32 bytes give the same scalar exactly if they
  agree modulo 2^253, and the packed value is the digest under the mask of the two verifiers. The premise is that
  each of the 32 values is below 256. A digest has eight preimages of the reduction among the 256-bit strings. A
  collision of the public input is a collision of SHA-256 truncated to 253 bits, so the generic birthday bound
  falls from 2^128 to about 2^126.5 evaluations.
- [`outer_public_inputs`](../Claims/WrapOuter.lean): for the operations that the pinned
  `commit_recursion_public_values` pushes, every assignment that satisfies the emitted opcodes has `VkeyHash` and
  `VkRoot` equal to the base 2^31 packing of the canonical values of the eight field elements. The statement is
  about the extracted operations, through the backend model and the opcode semantics below.

The packing of the committed-values digest inside the circuit is not proved. The extracted program contains its
operations, 31 bits for each of the 32 values, and the backend model is compared on them, but no theorem relates
them to `packBytes`. That the 32 values are bytes is a property of the public values of the core machine that the
recursion programs carry through; it is a premise here.

## What the outer circuit verifies

`verify_wrap_jagged_core` is the shard verifier that Compress and Shrink use, instantiated at another
configuration. It observes the key and the public values, verifies the LogUp-GKR proof, the zerocheck, the jagged
evaluation and the WHIR opening of the wrap proof, and recomputes the digest of the public values with
`PublicValuesOutputDigest::Root`. It takes no root of the allow-list: the wrap program has already checked the path
of the Shrink key, and the outer circuit only republishes `vk_root` from the public values.

The base field is emulated in the native field by the Go
[`koalabear.Chip`](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/recursion/gnark-ffi/go/zkm/koalabear/koalabear.go). A field element is a native value
together with an upper bound that the circuit builder tracks. Sums and products are formed over the integers and
reduced late: a result whose bound reaches 244 bits is reduced, and the operands of a product are reduced until
their bounds have at most 250 bits together. A reduction takes a quotient and a remainder from a hint, range-checks
the quotient, checks the remainder against the modulus by a limb of 7 bits over a limb of 24 bits, and asserts
`x = q * p + rem` in the native field. Extension elements are five such variables, multiplied modulo
`X^5 + X^2 - 1`.

The [chip model](../Projects/Ziren/ZkmRecursionGnark/Spec/Chip.lean) states the constraints of each base-field gadget as a relation, with hinted
values existentially quantified and a range check of `n` bits read as a bound.

- [`outer_reduce`](../Claims/WrapOuter.lean): in a native field of more than 253 bits, the constrained remainder of
  a value of at most 252 bits is its canonical residue.
- [`outer_field_arithmetic`](../Claims/WrapOuter.lean): `AddF`, `SubF`, `MulF` and `DivF` compute the sum,
  difference and product in KoalaBear and multiply by an inverse of the divisor. Inputs and outputs satisfy one
  invariant: the value is within the tracked bound and the bound is below 2^243. No integer that a gadget forms
  reaches the native modulus.
- [`outer_field_assertions`](../Claims/WrapOuter.lean): `AssertIsEqualF` and `AssertNotEqualF` hold only for equal
  and for distinct field elements.
- [`outer_canonical`](../Claims/WrapOuter.lean): the value that `CircuitFelt2Var` reads is the canonical
  representative.
- [`outer_field_order_limbs`](../Claims/WrapOuter.lean): the seven limbs that `Var2FieldOrderLimbs` returns for a
  BN254 scalar are canonical and are its seven low digits in base `p`. The challenger samples field elements from
  these limbs.

The extension gadgets, `MulFConst`, the Poseidon2 permutations and the bit decompositions are not modelled.

## What the circuit must enforce

The statement wanted of the gnark circuit is: if the constraints hold for the public inputs `VkeyHash`,
`CommittedValuesDigest` and `VkRoot`, then the native verifier of the wrap machine accepts a wrap proof under the
template's key, and the public values of that proof pack to the three inputs. The table lists everything this
needs. *Proved* means a theorem about a model of the code, *tested* means a comparison on samples, *open* means
neither. The [trust list](#trust-and-open-obligations) orders what is open.

| Part | What must hold | Code | State |
|---|---|---|---|
| gnark primitives | `ToBinary` gives the digits of the canonical value and bounds it, a looked-up range check bounds a value, `IsZero`, `Select` and `AssertIsDifferent` mean what their names say | gnark `v0.0.0-20240923234830-41125bc1909c` | open |
| Opcode interpreter | each of the 45 opcodes adds the constraints of its gadget on the variables it names | [`zkm.go`](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/recursion/gnark-ffi/go/zkm/zkm.go#L96-L297) | open |
| Base field | the quotient and the remainder of a reduction and the inverse are hints and must be constrained, and no sum or product reaches the native modulus | [`koalabear.go`](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/recursion/gnark-ffi/go/zkm/koalabear/koalabear.go) | proved for single gadgets |
| Extension field | the five hinted coefficients of an inverse are constrained, the lazy product of two elements stays below the native modulus, a coefficient that `Ext2Felt` returns is the coefficient of the element | the same file | open |
| Field-order limbs | seven limbs are the low digits of the canonical native value | the same file | proved for the gadget |
| Permutation of width 3 | the Go permutation is the one of the host | [`poseidon2.go`](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/recursion/gnark-ffi/go/zkm/poseidon2/poseidon2.go) | open |
| Permutation of width 16 | the Go permutation over the emulated field is the one of the recursion machine | [`poseidon2_koalabear.go`](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/recursion/gnark-ffi/go/zkm/poseidon2/poseidon2_koalabear.go) | open |
| Backend | the opcodes of a builder operation execute it | [`constraints/mod.rs`](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/recursion/compiler/src/constraints/mod.rs#L74-L424) | proved for the model, which is tested on two programs |
| Challenger | observations are packed without collision, and the samples are those of the native `MultiField32Challenger` | [`challenger.rs`](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/recursion/circuit/src/challenger.rs#L269-L409) | open |
| Merkle checks | a leaf is packed without collision, and the root is that of the native hash and compression | [`hash.rs`](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/recursion/circuit/src/hash.rs) | open |
| Main commitment | the field elements that the transcript absorbs for the main commitment are the digits of the root that the opening uses | [`wrap.rs`](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/recursion/circuit/src/machine/wrap.rs) | open |
| LogUp, zerocheck, jagged reduction | the circuit asserts the native equations for the chips of the wrap machine | [`shard.rs`](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/recursion/circuit/src/shard.rs) | open |
| Jagged evaluation and WHIR | the circuit asserts the native equations of the opening | [`whir_circuit.rs`](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/recursion/circuit/src/whir_circuit.rs) | open |
| Heights | the opened degree bits are bits and encode the heights of the template, which are constants of the circuit | `chip_height_bits_dispatch` in `hash.rs` | open |
| Root public values | `is_complete` is one and the digest is the hash of the public values | `wrap.rs` | open |
| Wrap key | the commitment and the start address of the key are those of the template, or are hashed into `VkeyHash` | [`build.rs`](https://github.com/ProjectZKM/Ziren/blob/0d7c47dcfb833e0b526dcb24a2374244f17e2d16/crates/prover/src/build.rs#L246-L283) | open |
| `VkeyHash`, `VkRoot` | each is the injective packing of eight canonical values | `commit_recursion_public_values` | proved for the extracted operations |
| `CommittedValuesDigest` | it is the packing of the 32 bytes of the digest | `commit_recursion_public_values` | open in the circuit, proved for the host |
| Template | the constraints depend on the shape of the template proof only, and not on its values | `build.rs` | open |
| gnark compiler, setup, provers, Solidity verifier | | | trusted |

The Go files are the same in the merged fixes at `bf38a7e3c4427674ecac294372bd715228900a91`. In the Rust circuit the
merged code also absorbs the root of the main commitment into the transcript after the prologue, draws all
out-of-domain points of a WHIR round before it absorbs their answers, and requires a shard to name every
preprocessed chip. The outer circuit takes the coefficients of an extension element from the element itself
(`Ext2Felt` in `koalabear.go` returns them), so the change of the hinted decomposition in the recursion programs
does not concern it.

## Constraint backend

The [backend model](../Projects/Ziren/ZkmRecursionGnark/Model/Constraints.lean) has one case for each of the 68 kinds of operation that `emit`
accepts and returns the opcodes with the names of their arguments. An immediate operand becomes a constant under a
fresh name `backend{k}`, and the model threads the counter. [`Ir.step`](../Projects/Ziren/ZkmRecursionGnark/Spec/Semantics.lean) gives an operation
its meaning on the values of the builder's names, and [`Constraint.step`](../Projects/Ziren/ZkmRecursionGnark/Spec/Semantics.lean) gives an opcode
its meaning on all names. The opcode semantics are written by hand from the `switch` in `Define`.

- [`outer_emit_sound`](../Claims/WrapOuter.lean): for every list of operations, values on which the emitted
  opcodes run execute the operations on the builder's names. The backend's own names do not occur in the
  conclusion.
- [`outer_emit_samples`](../Claims/WrapOuter.lean): the model returns the opcodes and the counter of the pinned
  backend on two programs, compared in the kernel. The [probe](../Projects/Ziren/ZkmRecursionGnark/extractor/constraints.rs) runs the pinned `emit`
  on a program with every accepted kind of operation and on the 3256 operations that the pinned
  `commit_recursion_public_values` pushes for 48 witness field elements. The [checker](../Projects/Ziren/ZkmRecursionGnark/check.py) compares the
  kinds of the model, of the backend source and of the first program, requires a `case` of the Go circuit for each
  of the 45 opcodes, and compares the digests of the eight files behind the hand models with the reviewed ones.

Limits of these statements:

- The meaning of an operation is the one the builder documents. A selection constrains its output only when the
  bit is zero or one. A quotient is a value whose product with the divisor is the dividend, and the divisor has an
  inverse. A bit decomposition of a native value states that the bits are the digits of some representative below
  2^n, which is unique only if 2^n is at most the native modulus or the gadget excludes other representatives.
- The opcode semantics take field and extension arithmetic as exact. They are connected to the chip model only on
  paper: the theorems on the chip are about single gadgets and are not composed with the opcode semantics.
- A `Parallel` block is printed as its operations in order, as the backend emits them.
- `emit` panics on a kind without an arm. That fails the build of the circuit and is not modelled.
- Agreement of the model with the backend on programs other than the two samples is trusted. The whole outer
  circuit has not been extracted.

## Verifying keys

Three keys are fixed in this stage.

- **The wrap key.** The outer circuit is built from a template proof. Outside the immutable-key mode it asserts
  that the commitment of the wrap key equals the constant of the template and that `pc_start` equals the
  template's. The chips of the wrap machine and their order are constants of the build. In the immutable-key mode
  the circuit instead replaces `VkeyHash` by the first element of the Poseidon2 permutation of
  `(vkey_hash, commitment, pc_start)`, and the Rust verifier recomputes that value from a stored part of the key.
- **The Shrink key.** The wrap program checks its path against `vk_root`, and the verifier compares `VkRoot` with
  its constant.
- **The Groth16 or PLONK key.** The proof starts with the first four bytes of the SHA-256 digest of the
  verifying key, which the Rust verifier [compares](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/verifier/src/groth16/mod.rs#L39-L55). The contract
  has the key as constants.

None of this is proved.

## Groth16 verifier

[`outer_groth16_check`](../Claims/WrapOuter.lean) is a statement about the shape of the check in
[`verify_groth16_algebraic`](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/verifier/src/groth16/verify.rs#L37-L71) over any bilinear pairing. The
loader stores the negation of `beta`, and the check multiplies four pairings with `-A` and `-beta`. The theorem
states that the verifier accepts exactly if the number of inputs is the number of points after the first and

```
e(A, B) = e(alpha, beta) * e(L, gamma) * e(C, delta),    L = K_0 + sum_i x_i K_{i+1}
```

holds for the points of the gnark file. The model is written by hand. Point decoding, subgroup checks, the pairing
of the `bn` crate, the decoding of the inputs and the Solidity verifier are not modelled, and the knowledge
soundness of Groth16 is not proved.

## Transfer of the recursion claims

The [shard claims](../TRUST.md#recursion-builder-extraction) were extracted with the inner configuration. The
builder functions are generic in the configuration, so the same Rust runs in the outer circuit. Whether a claim
carries over depends on what its model mentions. No probe has been rerun with `OuterConfig`; the table is a reading
of the source.

| Component | Carries over | Reason |
|---|---|---|
| Zerocheck, constraint folding, skip interpolation, partial sumcheck | yes, as statements about field and extension operations | only `Felt` and `Ext` arithmetic over KoalaBear and its quintic extension, which `OuterConfig` keeps |
| LogUp leaves, LogUp-GKR layers and circuit output | yes | same |
| Jagged evaluation, branching program, prefix evaluation, geometry and areas | partly | the arithmetic is the same; the bits of the prefix sums are `Var`s in the outer circuit and field elements in the inner one |
| WHIR arithmetic, rounds and folding | partly | the equations are the same; query indices come from `Var` bits |
| Duplex challenger, challenger encoding, transcripts | no | the outer challenger is `MultiField32Challenger`: it packs field elements into BN254 scalars, permutes with Poseidon2 of width 3 and samples through `Var2FieldOrderLimbs` |
| Merkle paths, leaf hashing, WHIR queries and layout | no | digests are one BN254 scalar, hashed with BN254 Poseidon2 |
| Verification key paths, program composition, Compose fold | not applicable | the outer circuit checks no path and folds nothing |
| Recursion machine rows and lowering | no | the outer circuit is not compiled to the recursion machine; the backend above takes the place of the lowering |
| Shrink public values and completion checks | not applicable | the outer circuit recomputes the root digest and republishes three values |

The wrap program itself, proved with the outer configuration but built over the inner builder configuration, is a
recursion program like Shrink: the claims on the machine rows and on the lowering apply to it as they apply to
Shrink, and its allow-list check is the one of [verification key paths](../TRUST.md#verification-key-paths). Its
prover hashes with BN254 Poseidon2, which matters to the verifier in the outer circuit and not to the program.

## Trust and open obligations

In the order in which an error would most plausibly break the statement "an accepted proof implies an accepted
wrap proof with these public values":

1. **The outer verifier as a whole.** No theorem states that the emitted opcodes verify a wrap proof. This needs
   the whole operation list extracted, the claims of the table re-established for `OuterConfig`, and the
   challenger and hash components proved for BN254 Poseidon2.
2. **The multi-field challenger.** Packing of observations, the sampling through field-order limbs and the
   decomposition of a commitment into field elements are specific to this stage. Only the limb gadget is proved.
3. **Opcode semantics against gnark.** `Constraint.step` is a hand model of `Define`, and the chip model is a hand
   model of the Go chip. gnark's `ToBinary`, `Select`, `IsZero`, `AssertIsDifferent`, the range checker and the
   hint mechanism are taken at their documented meaning. The gnark sources were not available to this work.
4. **Extension arithmetic.** `MulE`, `InvE`, `Ext2Felt` and the bound bookkeeping of the extension are not
   modelled.
5. **The committed-values digest in the circuit**, and the byte premise of its packing.
6. **Poseidon2 over BN254** in the Go circuit against the Rust permutation, and its use as a hash.
7. **The binding of the wrap key**, in both modes.
8. **Backend agreement beyond the samples**, and the serialization of the opcodes to JSON and back.
9. **gnark's compilation, setup and provers**, the trusted setup of Groth16, the knowledge soundness of Groth16
   and PLONK, the Solidity verifiers and the pairing implementations.
10. **PLONK and the designated-verifier variant.** Only the Groth16 equation is stated.

## Reproduction

`make check-wrap-outer` builds the claims, runs the probe on the pinned source and compares the
[generated module](../Projects/Ziren/ZkmRecursionGnark/Generated/Emitted.lean) byte for byte. `make check-wrap-outer-negative` changes four arms of
the pinned backend, three cases of the model and eleven statements, and requires the intended theorem to fail each
time.
