# Precompile rows

This target proves results of syscall rows of the pinned core machine. The rows of seven
[256-bit word chips](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/core/machine/src/u256_word/mod.rs)
write the result of their operation on the words they read. So do the rows of the two
[256-bit shift chips](#256-bit-shifts). The addition and multiplication
rows of the two base field chips and the rows of the four quadratic extension chips of the
[field tower](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/core/machine/src/syscall/precompiles/fptower/mod.rs)
write the reduced result. All their rows, with the base field subtraction, are also proved on
their [messages](#field-tower-rows-on-their-messages). The rows of the
[256-bit products](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/core/machine/src/syscall/precompiles/uint256/air.rs)
and of the [Weierstrass](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/core/machine/src/syscall/precompiles/weierstrass/mod.rs)
and [Ed25519](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/core/machine/src/syscall/precompiles/edwards/mod.rs)
chips write the product or the affine curve formula on their Memory messages. The proofs reuse the byte and carry lemmas of
[Alu](../Alu/README.md) and [AddSub](../AddSub/README.md) and the
[readable constraints](../Forms/README.md).

## Reproduction

Run these targets with the [VM prerequisites](../README.md#reproduction).

```sh
make check-vm-precompile
make check-vm-precompile-fields
make check-vm-precompile-curves
make check-vm-precompile-tower
make check-vm-precompile-shifts
make check-vm-precompile-negative
```

The first target is part of `make check-vm`. [check.py](check.py) verifies the Ziren archive,
runs the pinned Picus extractor and compares the SHA-256 digest of each output with the digest
that the readable form pins. It gives the three opaque byte relations of U256Bitwise the table
meaning [described for Alu](../Alu/README.md#lookup-meaning). The [driver](src/driver.rs) is
compiled into the temporary copy of the extractor as an example. It prints the Syscall and
Memory messages that the Rust lookup builder records for each row relation, after the selector
specialization of the extractor. [messages.py](messages.py) renders them in
[Extraction.lean](Extraction.lean). The check regenerates and compares that file, then compiles
the proofs and audits all 73 public theorems. Use `--write` when reviewing an update.

The second target is part of `make check-all` and covers the [field rows](#field-operations).
The third is also part of it and covers the [products and curve rows](#256-bit-products-and-curve-rows).
So is the fourth, which covers the [field tower on its messages](#field-tower-rows-on-their-messages),
and the fifth, which covers the [shifts](#256-bit-shifts).

The last target is part of `make check-all`. [negative.py](negative.py) changes the Rust AIR
at four sites, reruns the extractor for each and requires the named module or theorem to fail.
Three changes alter a constraint and fail the link of the readable form. The fourth moves the
comparison flag to another byte and fails the result theorem on the messages. It then alters
eleven claims and requires the first error in the altered theorem. For the field rows it
changes the Rust rows at four sites, two of them in the extension chips, and requires the
proof generator to refuse each. It then alters three generated statements. For the products and
curve rows it changes the Rust rows at seven sites and requires the certificate search to refuse
the chip. It moves the clock of an `ED_ADD` write, which fails the theorem on the accesses, and
alters two certificates and seven statements. For the field tower it changes the Rust rows at
three sites, one of them in the subtraction, and requires the certificate search to refuse the
row. It receives a subtraction under the number of a multiplication and moves the clock of a
written element, which fail the theorems on the accesses. It alters a certificate and six
statements. For the shifts it changes two sums of the Rust rows, which the certificate search
refuses, moves the clock, which fails the theorem on the accesses, and alters the check of a
certificate and four statements.

## 256-bit word operations

A slot is eight little-endian 32-bit words of four bytes each. `Encodes256 ws v` states that
every limb of the eight words `ws` is a byte and that their value is the 256-bit vector `v`.
A row sends the previous state of each word it accesses to the Memory bus and receives the new
state. `*_reads` and `*_writes` are those two lists of messages. Rows with two slots list word
`i` of `y` at position `2i` and word `i` of `x` at position `2i+1`. Below, `x` and `y` are
the values of the previous states and the result is the value of the new state of `x`.

Each `u256_*_bus` theorem in [U256Bus](U256Bus.lean) holds for every row that satisfies the
extracted relation of its operation. It has no other premise.

| Chip | Operation | New value of `x` |
|---|---|---|
| U256AddSub | `U256_ADD`, `U256_SUB` | `y + x` and `y - x` modulo 2²⁵⁶ |
| U256Bitwise | `U256_AND`, `U256_OR`, `U256_XOR` | The bitwise operation of `y` and `x` |
| U256Bitwise | `U256_NOT` | The complement of `x`. The row accesses no `y`. |
| U256Compare | `U256_LT`, `U256_GT` | One when `y < x` or `x < y` as unsigned integers, else zero |
| U256Compare | `U256_SLT`, `U256_SGT` | The same for two's complement integers |
| U256Compare | `U256_EQ` | One when `y = x`, else zero |
| U256Compare | `U256_ISZERO` | One when `x = 0`, else zero. The row accesses no `y`. |
| U256Copy | `U256_COPY` | `y` |
| U256RevCopy | `U256_REVCOPY` | The 32 bytes of `y` in reverse order, stated on the byte lists |
| U256Swap | `U256_SWAP` | `y`. The new value of `y` is the previous `x`. |
| U256Set | `U256_SET` | The zero extension of the 32-bit argument `a1` of the syscall message |

The comparison results are full slots: the flag in the low byte and zero in the other 31.

`u256_keeps_y` states that every row with two slots other than `U256_SWAP` writes `y` back
unchanged. `u256_slots` states that word `i` of `x` is at address `a0 + 4i` and word `i` of
`y` at `a1 + 4i`, where the row forms `a0` and `a1` from the 16-bit halves in its syscall
message. The sums are field expressions. [Extraction.lean](Extraction.lean) also shows the
syscall number, shard and clock of each message. Every write carries the clock of the call
plus one.

The theorems of [U256AddSub](U256AddSub.lean), [U256Bitwise](U256Bitwise.lean),
[U256Compare](U256Compare.lean) and [U256Move](U256Move.lean) state the same results on the
named columns of the readable form and on the ports of the raw relation. The ports list only
the columns of a written word and omit its constant limbs, so the comparison, copy and set
results are complete only on the messages.
[Word256](Word256.lean) and [Borrow256](Borrow256.lean) hold the 256-bit value, carry and
borrow lemmas.

## 256-bit shifts

The theorems of [ShiftBus](ShiftBus.lean) hold for every row that satisfies the extracted relation
of its operation and have no other premise. `x` and `y` are as above, and `y` is the amount.

| Theorem | Operation | New value of `x` |
|---|---|---|
| `u256_shl_bus` | `U256_SHL` | `x <<< y` modulo 2²⁵⁶ |
| `u256_shr_bus` | `U256_SHR` | `x >>> y` with zero fill |
| `u256_sar_bus` | `U256_SAR` | `x >>> y` with the sign bit of `x` as fill |

The operations are those of Lean's bit vectors. The amount is the full 256-bit value of `y` and is
not reduced. For `y ≥ 256` the first two results are zero and the third is zero or 2²⁵⁶ - 1. The
chip does not range-check the bytes of its result. The theorems prove that they are bytes.
`u256_shift_slots` states the syscall number, the addresses of both slots as in `u256_slots`, and
that every write carries the shard of the call and its clock plus one. `y` is written back
unchanged. The range of the two pointers is not restated. Determinism of the three operations is
in the [second batch](../Legacy/Batch/second.md).

The relations have 337 and 361 variables and no readable form. The proofs use the row type and the
certificates of the [curve rows](#256-bit-products-and-curve-rows). [shifts.py](shifts.py) finds,
for each equation of the Rust `eval`, the extracted equations that add up to it.
[ShiftCheck](ShiftCheck.lean) checks them in the kernel, derives the one-hot amounts and the split
of every byte, and [ShiftDigits](ShiftDigits.lean) computes the value of the shifted digits. The
three generated row modules are not kept in the repository. The audit covers the 98 public theorems
of the committed modules. Use `check.py --shifts --write` when reviewing an update.

## Field operations

`limbs l` is the little-endian base-256 value of the limbs of `l` over the integers. The
theorems of [FieldOps](FieldOps.lean) hold for every row that satisfies the extracted relation
of its selector and have no other premise. So do the product theorems of
[Fp2Ops](Fp2Ops.lean). One relation covers the addition and the subtraction of an extension
chip. Those theorems therefore also assume the value that the row receives for the call, the
syscall number plus 2^16 times its extra cycles, and `*_flag` proves that it fixes the operation.

| Chip | Theorem | New value of `x` |
|---|---|---|
| Bn254FpOpAssign | `bn254_fp_add`, `bn254_fp_mul` | `(x + y) mod p` and `(x * y) mod p` |
| Bls12381FpOpAssign | `bls12381_fp_add`, `bls12381_fp_mul` | The same for the BLS12-381 modulus |
| Bn254Fp2AddSubAssign | `bn254_fp2_add`, `bn254_fp2_sub` | `(x + y) mod p` and `(x - y) mod p` in each of the two components, for the syscall values 65577 and 65578 |
| Bls12831Fp2AddSubAssign | `bls12381_fp2_add`, `bls12381_fp2_sub` | The same for the BLS12-381 modulus and the values 65571 and 65572 |
| Bn254Fp2MulAssign | `bn254_fp2_mul` | `(x0 y0 - x1 y1) mod p` and `(x0 y1 + x1 y0) mod p`, the components of the product with `u² = -1` |
| Bls12831Fp2MulAssign | `bls12381_fp2_mul` | The same for the BLS12-381 modulus |

Here `x` and `y` are the values of the 8 or 12 words per base field element that the row reads,
and the result is the value of the words it writes to `x`. The operands need not be reduced.
The moduli are the numbers `bn254P` and `bls12381P`. `bn254P_prime` and `bls12381P_prime`
restate the [vendored primality proofs](../ZirenDet/lean4/ZirenDet/Proof/Primes.lean). The
chip names are those of the pinned source.

A row constrains the coefficients of `a op b - r - c p - w (X - 256)` to vanish in the
KoalaBear field, where the operands, the result `r`, the carry `c` and the witness `w` are
polynomials of range-checked limbs. [fieldop.py](fieldop.py) reads the coefficients from the
extracted relation and writes a Lean proof for each operation of a relation in three steps.
Every coefficient is too small to wrap, so it vanishes over the integers. The coefficients sum to
`a op b = r + c p` at `X = 256`. The comparison flags of the row put `r` below `p`, by the
lemmas of [FieldRange](FieldRange.lean). The script checks the second step with its own
arithmetic before it writes and stops if the relation has another shape. It is not trusted:
Lean checks the generated modules, and the audit lists their 56 public theorems with the 29
of the committed modules. The fourteen generated modules have between 7,000 and 31,000 lines
and are not kept in the repository. A product row holds four base field products with
intermediate results, a subtraction and an addition. Only the two written components are
compared with the modulus, and the theorem combines the six identities.

## Field tower rows on their messages

The theorems of [TowerBus](TowerBus.lean) hold for every row that satisfies the extracted relation
of its operation. Those of an extension addition or subtraction also assume the syscall number of
the call, which selects the operation. `num n i ms` is the integer value of the `n` words of the
messages `ms` from position `i` on.

| Theorems, for `bn254` and `bls12381` | New value of `x` |
|---|---|
| `*_fp_add_bus`, `*_fp_sub_bus`, `*_fp_mul_bus` | `(x + y) mod p`, `(x - y) mod p` and `(x * y) mod p` |
| `*_fp2_add_bus`, `*_fp2_sub_bus` | The same sum and difference in each of the two components |
| `*_fp2_mul_bus` | `(x0 y0 - x1 y1) mod p` and `(x0 y1 + x1 y0) mod p` |

**Subtraction.** A base field chip marks its addition and multiplication flags as selectors and
leaves the subtraction flag unmarked. The extractor therefore writes no relation for a
subtraction. [subtraction.rs](src/subtraction.rs) is compiled into the temporary copy of the
extractor as an example. It adds the flag to the list of selectors and calls the library of the
extractor with its default options, and [check.py](check.py) pins the digests of the two
relations. The Rust `eval` states a subtraction as the addition `r + y = x + c p`, where the
result `r` takes the place of an operand.

**What a row guarantees for unreduced operands.** The operands are any integers of 32 or 48 bytes.

- The written element is the representative in `[0, p)`, also when `x` or `y` is not reduced and
  when `x < y`.
- The carry `c` is not negative, so a subtraction row exists only if `x < y + p`. `*_fp_sub_operands`
  and `*_fp2_sub_operands` state this bound. For reduced operands it always holds. A call with
  `x ≥ y + p` has no row.
- No row states that an operand is reduced, and `y` is written back as it was read.
- The theorems do not state that a row exists when the bound holds.

**Accesses.** `*_slots` gives the call `[shard, clk, id, x, y]` with its syscall number, and the
address, shard and clock of every word. The result carries the clock of the call plus one and `y`
the clock of the call. `y` is written back unchanged, every written limb is a byte, and both
pointers are in range as [below](#256-bit-products-and-curve-rows).

**Determinism.** `*_deterministic` states that two rows of a relation with the same call and the
same previous states have the same new states. It follows from the results and the accesses.

**Method.** [tower.py](tower.py) uses the checker and the certificates of the
[curve rows](#256-bit-products-and-curve-rows), and [TowerRow](TowerRow.lean) derives the
statements. The ten generated row modules have between 240 and 980 lines and are not kept in the
repository. The [messages](TowerMessages.lean) are, and the check compares them with the driver
output. The audit covers the 120 public theorems of the committed modules. Use
`check.py --tower --write` when reviewing an update.

## 256-bit products and curve rows

The theorems of [Uint256Bus](Uint256Bus.lean), [WeierstrassBus](WeierstrassBus.lean) and
[EdwardsBus](EdwardsBus.lean) hold for every row that satisfies the extracted relation of its
chip and have no other premise. `num n i ms` is the integer value of the `n` words of the
messages `ms` from position `i` on. `*_bus` states the result and `*_slots` the call and the
accesses.

| Theorems | Result |
|---|---|
| `uint256_mulmod` | `x y mod m`, and `x y mod 2²⁵⁶` if `m = 0` |
| `u256x2048_mul` | `a b = lo + 2²⁰⁴⁸ hi` with 2048-bit `b` and `lo` and 256-bit `a` and `hi` |
| `secp256k1_double`, `secp256r1_double`, `bn254_double`, `bls12381_double` | Mathlib's `addX` and `addY` at the tangent slope of the point |
| `secp256k1_add`, `secp256r1_add`, `bn254_add`, `bls12381_add` | `addX` and `addY` at the chord slope of the two points |
| `secp256k1_decompress`, `secp256r1_decompress`, `bls12381_decompress` | The `y` of a point with the given `x` |
| `ed_add` | `(x₁y₂ + x₂y₁)/(1 + d x₁x₂y₁y₂)` and `(y₁y₂ + x₁x₂)/(1 - d x₁x₂y₁y₂)` |
| `ed_decompress` | The `x` of a point of `-x² + y² = 1 + d x² y²` with the given `y` |

**Canonical form.** Every written coordinate is below the field modulus. The coordinates that an
addition or a doubling reads are taken modulo `p` and need not be reduced. A decompression row
requires the coordinate it reads to be below `p`. The result of `uint256_mulmod` is below `m`.

**Exceptional inputs.** These statements follow from the conclusions.

- An addition row exists only if the two `x` coordinates differ modulo `p`. Equal points, a point
  and its negative and unreduced copies of them have no row.
- A doubling row exists only if `y` is not zero modulo `p`.
- The chips represent no point at infinity. They treat `(0, 0)` as any other pair.
- No addition or doubling row checks that a point is on its curve. The formulas hold for all
  coordinates. `Doubles.point` and `Adds.point` give the sum in the group `W.Point` of Mathlib
  when the inputs are nonsingular points, and `*_nonsingular` shows that every affine point of
  the four curves is.
- The denominators of `ed_add` are not zero in any row, for points off the curve as well. A zero
  denominator would force a zero numerator and make `d` a square. `ed25519D_nonsquare` excludes
  that.
- A decompression row exists only if the curve has a point with the given coordinate.

**Sign.** The sign is the second argument of the call and the row constrains it to a bit.
`EvenOdd` states that the written root has the parity of the sign or is zero. It applies to
secp256k1, secp256r1 and Ed25519. For Ed25519 the root is zero when `y² = 1`, and the row then
accepts both signs. `LowHigh` applies to BLS12-381. The root is the one above `p/2` for sign one
and the one below for sign zero. `EvenOdd.unique`, `LowHigh.unique` and `ed_decompress_unique`
show that at most one value satisfies the conclusion, so the row determines its output.

**Accesses.** `*_slots` gives the syscall number and the arguments in the call
`[shard, clk, id, a0, a1]`, and the address, shard and clock of every word. The results of the
two products and of the additions carry the clock of the call plus one. The results of the
doublings and decompressions carry the clock of the call. Operands that are not overwritten are
written back unchanged. Every written limb is a byte, so the value of a result determines its
words. `PtrTo span a` states that a pointer is word-aligned, at least `0x10000`
and ends below `0x7F000000`, so the word addresses do not wrap. The two result pointers of
`U256XU2048_MUL` are the values of the registers `A2` and `A3`, which the row reads.

**Method.** [RowData](RowData.lean) turns a relation into data, and the kernel checks by
unfolding that a row which satisfies the relation satisfies the data. [RowCheck](RowCheck.lean)
defines a checker on that data and proves it sound. An accepted field operation satisfies
`a b + … = r + c p` over the integers, because each coefficient follows from the extracted
equations and is too small to wrap. An accepted comparison satisfies `r < p`. The kernel
evaluates the checker. [rowcert.py](rowcert.py) finds the certificates, the extracted equations
that add up to each coefficient, and [curves.py](curves.py) lists the operations of each chip in
the order of its Rust `eval`. Neither script is trusted. [CurveRow](CurveRow.lean) and
[CurveFormula](CurveFormula.lean) derive the statements from the operations. The fifteen
generated row modules are not kept in the repository. The message modules are, and the check
compares them with the driver output. Use `--curves --write` when reviewing an update. The audit
covers the 124 public theorems of the committed modules. Their axioms include those of the
generated modules they use.

## Premises and limits

- **Extraction.** The row relations are the output of the pinned Picus extractor, as for the
  other [VM targets](../README.md). The extractor writes each byte range lookup as a bound on
  the value. The message lists come from the driver, which reads the lookups that
  `Chip::sends` and `Chip::receives` record. Both are trusted to agree with the Rust `eval`.
- **Buses.** The theorems concern the messages of one row. That the previous states equal the
  memory contents, that the new states reach later readers and that a CPU row sends the
  matching syscall message are properties of the Memory and Syscall buses. They are not proved
  here.
- **Bytes read.** Every limb a row reads is constrained to be a byte, except the previous value
  of `x` in a `U256_COPY`, `U256_REVCOPY` or `U256_SET` row, which the row overwrites without
  using it. The conclusions therefore include the byte bounds of the written words.
- **Addresses.** A pointer is four times one column plus 65536 times another, and the row
  range-checks it. The range is restated only for the products, curve and field tower rows. The
  executor rejects a call whose slots are unaligned, outside the permitted region or overlapping. That no row exists for overlapping
  slots follows from the timestamps of the Memory bus and is not proved here.
- **Executor.** We compared each operation with
  [u256_word.rs](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/core/executor/src/syscalls/u256_word.rs)
  by reading, and the products and curve rows with the
  [precompiles](https://github.com/ProjectZKM/Ziren/tree/bf38a7e3c4427674ecac294372bd715228900a91/crates/core/executor/src/syscalls/precompiles)
  of the executor. No Lean model of the executor is involved. The theorems do not state that the
  executor and the row accept the same inputs.
- **Existence.** No theorem states that a satisfying row exists for given operands. The
  [row test](../Trace/README.md) evaluates the relations on rows of real traces.
- **Row type.** The rows of the product and curve chips have up to 3,500 columns. The check
  declares such a row as a function from column numbers to the field and keeps the text of the
  constraints.
- **Field rows.** The theorems of the section on [field operations](#field-operations) are stated
  on the ports of the raw relation. These list every limb read and written, and no address,
  clock or syscall number except the one of an extension addition and subtraction row. The
  theorems on the messages have all of them.
- **Base field subtraction.** The extractor itself writes no relation for a row with the
  subtraction flag. The one used here comes from its library with that flag added to the list of
  selectors, and is trusted as the others are.
- **Registration.** The rows, the relations and their proofs are generated in the check and are
  not modules of this library. Their theorems are in the audits of this directory and not in
  `claims.toml`, `tests/Audit.lean` or `Claims/`.
- **Not covered.** The hash rows are not covered here. They are in [Hash](../Hash/README.md).
