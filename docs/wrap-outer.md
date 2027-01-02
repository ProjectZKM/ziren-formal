# Wrap and Outer Circuit

The last stage of the proof pipeline turns a recursion proof over KoalaBear into a Groth16 or PLONK proof over
BN254 that a contract can check. This page surveys that stage at Ziren revision
`bf38a7e3c4427674ecac294372bd715228900a91`, states what is proved about it and lists what is trusted.
The proved part covers the way from the constraints of the Go circuit to the builder operations, the packing of the
public inputs, the native LogUp, zerocheck and reduction equations of the wrap proof with its key, heights and
public values, and the equation of the Rust Groth16 verifier. The challenger, the jagged evaluation and the WHIR
opening inside the outer circuit are not proved.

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

- [`outer_circuit_digest`](../Claims/OuterCircuit.lean): `CommittedValuesDigest` is `packBytes` of the canonical values
  of the 32 field elements, if the first of them is a byte. The circuit takes 31 bits of every value, so it does not
  check that the others are bytes.

That the 32 values are bytes is a property of the public values of the core machine that the recursion programs
carry through; it is a premise here.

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

### From the constraints to the builder operations

The gadgets above are composed into a model of the whole circuit.

- The [gnark model](../Projects/Ziren/ZkmRecursionGnark/Spec/Gnark.lean) lists the constraints of `ToBinary`, of the
  commitment range checker, of `IsZero`, `Select` and `AssertIsDifferent`, read from the sources of
  `github.com/jtguibas/gnark` at `v0.0.0-20240923234830-41125bc1909c`, which `go.mod` selects.
  [`outer_to_binary`](../Claims/OuterCircuit.lean): the digits are those of the canonical value for every number of digits. The circuit asks
  for 256 digits when it splits a commitment; gnark then compares them with the native modulus and returns zero
  for the digits above the size of the field. [`outer_lookup_range`](../Claims/OuterCircuit.lean): the range check bounds the value, if
  every looked-up limb is in the table. With Groth16 every range check is a `ToBinary`.
- The [extension model](../Projects/Ziren/ZkmRecursionGnark/Spec/Extension.lean) has the gadgets of the extension
  field. [`outer_extension_arithmetic`](../Claims/OuterCircuit.lean): a product forms 25 lazy products of at most 244 bits and folds them
  below 2^249. The five hinted coefficients of an inverse are constrained by 31 bits each and by the product.
- The [permutation model](../Projects/Ziren/ZkmRecursionGnark/Spec/Permutation.lean) has both permutations. The
  one of width 16 is proved to be the permutation of the recursion machine. The one of width 3 adds no hint; its
  constants are those of the host and [`outer_permutation_samples`](../Claims/OuterCircuit.lean) evaluates it on two inputs of the host.
- The [circuit model](../Projects/Ziren/ZkmRecursionGnark/Spec/Circuit.lean) has one case for each opcode, over
  variables with their tracked bounds, and includes the reduced operands that `fitF` and `fitE` write back.
  [`outer_circuit_sound`](../Claims/OuterCircuit.lean): for every list of builder operations, values that satisfy the constraints of the
  emitted opcodes run the operations on the field elements that the variables stand for. All hints are
  existentially quantified. The premises are that the initial variables are within their bounds, that the
  witness passes the range checks at the start of `Define`, that constants have at most 32 bits and that a native
  value is split into seven limbs. The backend writes canonical constants, and the challenger asks for seven limbs.
- [`outer_circuit_inputs`](../Claims/OuterCircuit.lean) applies this to the extracted public-input program: `VkeyHash` and `VkRoot` are bound
  by the constraints to canonical values, so one assignment has one verifying-key digest and one root.

The models are written by hand. The checker compares the digests of the Go files and of `go.mod` and `go.sum`
with the reviewed ones and reads the constants of both permutations from `constants.go` and `diagonal.go`.

## What the circuit must enforce

The statement wanted of the gnark circuit is: if the constraints hold for the public inputs `VkeyHash`,
`CommittedValuesDigest` and `VkRoot`, then the native verifier of the wrap machine accepts a wrap proof under the
template's key, and the public values of that proof pack to the three inputs. The table lists everything this
needs. *Proved* means a theorem about a model of the code, *tested* means a comparison on samples, *open* means
neither. The [trust list](#trust-and-open-obligations) orders what is open.

| Part | What must hold | Code | State |
|---|---|---|---|
| gnark primitives | `ToBinary` gives the digits of the canonical value and bounds it, a looked-up range check bounds a value, `IsZero`, `Select` and `AssertIsDifferent` mean what their names say | gnark `v0.0.0-20240923234830-41125bc1909c` | proved for a model: [`outer_to_binary`](../Claims/OuterCircuit.lean), [`outer_lookup_range`](../Claims/OuterCircuit.lean), [`outer_gnark_gadgets`](../Claims/OuterCircuit.lean). The error of the lookup argument is trusted |
| Opcode interpreter | each of the 45 opcodes adds the constraints of its gadget on the variables it names. `Define` has a 46th case, `InvE`, which the model leaves out: the Rust backend declares the name and never emits it. `check.py` compares the Rust, Go and model lists | [`zkm.go`](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/recursion/gnark-ffi/go/zkm/zkm.go#L96-L297) | proved for a model: [`outer_circuit_sound`](../Claims/OuterCircuit.lean) |
| Base field | the quotient and the remainder of a reduction and the inverse are hints and must be constrained, and no sum or product reaches the native modulus | [`koalabear.go`](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/recursion/gnark-ffi/go/zkm/koalabear/koalabear.go) | proved for a model, for single gadgets and in every list of opcodes |
| Extension field | the five hinted coefficients of an inverse are constrained, the lazy product of two elements stays below the native modulus, a coefficient that `Ext2Felt` returns is the coefficient of the element | the same file | proved for a model: [`outer_extension_arithmetic`](../Claims/OuterCircuit.lean), [`outer_circuit_sound`](../Claims/OuterCircuit.lean) |
| Field-order limbs | seven limbs are the low digits of the canonical native value | the same file | proved for a model, for the gadget and in every list of opcodes |
| Permutation of width 3 | the Go permutation is the one of the host | [`poseidon2.go`](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/recursion/gnark-ffi/go/zkm/poseidon2/poseidon2.go) | equal constants proved, equal values tested on two inputs: [`outer_permutation_samples`](../Claims/OuterCircuit.lean) |
| Permutation of width 16 | the Go permutation over the emulated field is the one of the recursion machine | [`poseidon2_koalabear.go`](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/recursion/gnark-ffi/go/zkm/poseidon2/poseidon2_koalabear.go) | proved for a model, as a part of [`outer_circuit_sound`](../Claims/OuterCircuit.lean) |
| Backend | the opcodes of a builder operation execute it | [`constraints/mod.rs`](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/recursion/compiler/src/constraints/mod.rs#L74-L424) | proved for the model, which is tested on every operation of the [whole circuit](#the-whole-circuit) and compared in the kernel on two programs |
| Challenger | observations are packed without collision, and the samples are those of the native `MultiField32Challenger` | [`challenger.rs`](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/recursion/circuit/src/challenger.rs#L269-L409) | open |
| Merkle checks | a leaf is packed without collision, and the root is that of the native hash and compression | [`hash.rs`](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/recursion/circuit/src/hash.rs) | open |
| Main commitment | the field elements that the transcript absorbs for the main commitment are the digits of the root that the opening uses | [`wrap.rs`](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/recursion/circuit/src/machine/wrap.rs) | proved: [`outer_wrap_checks`](../Claims/OuterCircuit.lean), for the extracted circuit |
| LogUp, zerocheck, jagged reduction | the circuit asserts the native equations for the chips of the wrap machine | [`shard.rs`](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/recursion/circuit/src/shard.rs) | proved up to the challenges and the final evaluations: [`outer_wrap_checks`](../Claims/OuterCircuit.lean), for the extracted circuit |
| Jagged evaluation and WHIR | the circuit asserts the native equations of the opening | [`whir_circuit.rs`](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/recursion/circuit/src/whir_circuit.rs) | open |
| Heights | the opened degree bits are bits and encode the heights of the template, which are constants of the circuit | `chip_height_bits_dispatch` in `hash.rs` | proved: [`outer_wrap_checks`](../Claims/OuterCircuit.lean), for the extracted circuit |
| Root public values | `is_complete` is one and the digest is the hash of the public values | `wrap.rs` | proved: [`outer_wrap_checks`](../Claims/OuterCircuit.lean), for the extracted circuit |
| Wrap key | the commitment and the start address of the key are those of the template, or are hashed into `VkeyHash` | [`build.rs`](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/prover/src/build.rs#L246-L283) | proved for the comparison with the template: [`outer_wrap_checks`](../Claims/OuterCircuit.lean). The mode with an immutable key is open |
| `VkeyHash`, `VkRoot` | each is the injective packing of eight canonical values | `commit_recursion_public_values` | proved down to the constraints: [`outer_wrap_checks`](../Claims/OuterCircuit.lean), [`outer_circuit_inputs`](../Claims/OuterCircuit.lean) |
| `CommittedValuesDigest` | it is the packing of the 32 bytes of the digest | `commit_recursion_public_values` | proved down to the constraints: [`outer_wrap_checks`](../Claims/OuterCircuit.lean), [`outer_circuit_digest`](../Claims/OuterCircuit.lean). The premise is that the first of the 32 values is a byte, and that all are for the relation to the SHA-256 digest |
| Template | the constraints depend on the shape of the template proof only, and not on its values | `build.rs` | open |
| gnark compiler, setup, provers, Solidity verifier | | | trusted |

The Go files did not change with the fixes that were merged at this revision, and every model of this page holds
for the revision before, `0d7c47dcfb833e0b526dcb24a2374244f17e2d16`, as well. In the Rust circuit the fixes absorb
the root of the main commitment into the transcript after the prologue, draw all out-of-domain points of a WHIR
round before their answers are absorbed, and require a shard to name every preprocessed chip. The outer circuit
takes the coefficients of an extension element from the element itself (`Ext2Felt` in `koalabear.go` returns
them), so the change of the hinted decomposition in the recursion programs does not concern it.

## The whole circuit

`make check-outer-circuit` builds the circuit that [`build_outer_circuit`](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/prover/src/build.rs#L246-L283) builds,
on a dummy proof of the wrap machine with 32 rows in each of its seven chips and zero values. It has 427513 builder
operations and 555733 opcodes. The operations are not committed; [`Circuit.json`](../Projects/Ziren/ZkmRecursionGnark/Generated/Circuit.json)
pins their digests. The [driver](../Projects/Ziren/ZkmRecursionGnark/circuit.py) makes four checks.

1. The backend model returns the opcodes of the pinned backend for all operations, and every operation is regular
   as `outer_circuit_sound` asks.
2. [`tools/Equations.lean`](../tools/Equations.lean) finds the equations of LogUp, of the zerocheck and of the jagged
   reduction in the operations and writes a [certificate](recursion-equations.md#how-a-certificate-is-checked). The
   kernel checks it. The circuit runs the same Rust as the recursion programs, so the form of the certificate is the same.
3. The circuit carries each of the 30194 operations of the certificate: no later operation assigns a variable that
   it reads or assigns.
4. The circuit has the [parts](../Projects/Ziren/ZkmRecursionGnark/Spec/Parts.lean) for the key, the main commitment,
   the heights, the public values and the public inputs, next to each other where the model has them so.

The names in check 4 are taken from the places where the verifier uses the values, not from the assertions: the two
roots from the Merkle checks of the opening, the public values from their log in the zerocheck, and the observed
commitment from the shard prologue. A verifier that drops an assertion cannot pass with another name in its place.

The Lean interpreter makes the checks 1, 3 and 4 with [`tools/OuterCircuit.lean`](../tools/OuterCircuit.lean). The kernel
does not evaluate them on half a million operations.

- [`outer_carried_operations`](../Claims/OuterCircuit.lean): a carried operation holds in the semantics of the recursion
  compiler for the final values of the variables.
- [`outer_equations`](../Claims/OuterCircuit.lean): a circuit that carries a certificate satisfies the native equations.
  The constraint folding of the seven chips is the native one; the kernel checks their tables with the certificate.
- [`outer_wrap_checks`](../Claims/OuterCircuit.lean) collects what the circuit says of the wrap proof in
  [`Checks`](../Projects/Ziren/ZkmRecursionGnark/Spec/Wrap.lean): the key is the template's, the observed main commitment
  has the four digits in base 2^64 of the opened root as the native `digest_felts` computes them, the preprocessed
  root is the commitment of the key, the native equations hold, the opened degree bits are the bits of the template's
  heights, `is_complete` is one, the digest is the hash of the key digest, the committed-values digest, the exit code
  and the root of the allow-list, and the three public inputs are packings of these values.

What this leaves open. The challenges are registers of the certificate, and no theorem says that they are the
samples of the native challenger. The final evaluation of the inner sumcheck and the value of the committed
polynomial are free in the reduction; the prefix-sum evaluation and the WHIR opening have to supply them. The exit
code is part of the hashed statement and not of the public inputs; the Normalize program asserts that it is zero. The
circuit of the setup is built on a real proof with other heights, and that its operations differ from the ones here
in constants only is not checked.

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
  inverse. A bit decomposition of a native value states that the bits are the digits of its canonical
  representative, which is below 2^n.
- The opcode semantics take field and extension arithmetic as exact. `outer_circuit_sound` derives them from the
  circuit model.
- A `Parallel` block is printed as its operations in order, as the backend emits them.
- `emit` panics on a kind without an arm. That fails the build of the circuit and is not modelled.
- Agreement of the model with the backend is compared on the two samples in the kernel and on the
  [whole circuit](#the-whole-circuit) by the interpreter.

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

Outside the immutable-key mode the comparison with the template is a part of
[`outer_wrap_checks`](../Claims/OuterCircuit.lean). The rest is not proved.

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

1. **The opening.** No theorem states that the circuit asserts the jagged evaluation and the WHIR opening, and
   the challenges of the proved equations are not derived from the transcript.
2. **The multi-field challenger.** Packing of observations, the sampling through field-order limbs and the
   decomposition of a commitment into field elements are specific to this stage. Only the limb gadget is proved.
3. **The Go models.** The circuit model, the chip models and the gnark model are written by hand. That a looked-up
   value is in the table rests on the log-derivative argument over a commitment, and that the two builders of gnark
   add the modelled constraints is read from their sources.
4. **The JSON file** between the backend and the Go circuit.
5. **The byte premise** of the packing of the committed-values digest.
6. **Poseidon2 over BN254** in the Go circuit against the Rust permutation on other inputs than the two samples, and
   its use as a hash.
7. **The wrap key** in the mode with an immutable key, and the template: that the circuit does not depend on its
   values.
8. **The extraction**: the dummy proof, the printer of the operations and the interpreter that runs the checks on them.
9. **gnark's compilation, setup and provers**, the trusted setup of Groth16, the knowledge soundness of Groth16
   and PLONK, the Solidity verifiers and the pairing implementations.
10. **PLONK and the designated-verifier variant.** Only the Groth16 equation is stated.

## Reproduction

`make check-wrap-outer` builds the claims, runs the probe on the pinned source and compares the generated modules
for the [opcodes](../Projects/Ziren/ZkmRecursionGnark/Generated/Emitted.lean) and the
[permutations](../Projects/Ziren/ZkmRecursionGnark/Generated/Permutation.lean) byte for byte.
`make check-wrap-outer-negative` changes four arms of the pinned backend, three cases of its model, fourteen
constraints or values of the Go models, six conditions or operations of the parts, three constants and seventeen
statements, and requires the intended theorem to fail each time. `make check-outer-circuit` builds and checks the whole
circuit in about five minutes, and `make check-outer-circuit-negative` requires the check to fail on eight changed
verifiers and three changed extractions.
