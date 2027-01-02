# SHA-256 and Keccak precompiles

Six chips of the core machine serve the syscalls `SHA_EXTEND`, `SHA_COMPRESS` and
`KECCAK_SPONGE`. Each syscall has a control chip that receives the syscall and a worker
chip that does the rounds. The rows of one call are linked by the PrecompileChain bus.
This component extracts the chips at
[Ziren bf38a7e3](https://github.com/ProjectZKM/Ziren/tree/bf38a7e3c4427674ecac294372bd715228900a91)
and proves that a complete call leaves the output of the hash function in memory.

The four Keccak rounds of a worker row are not constraints of the chip. `keccak_sponge_call`
takes them as the premise `Layered`. [`keccak_sponge_call_layers`](../../../../Claims/KeccakLayers.lean)
replaces that premise by acceptance of the layered sumchecks of the shard off an explicit bad
set, of at most `20114 + 1605 + 18` challenges in each coordinate, below `2^-140` over the
quintic extension ([Keccak rounds](#keccak-rounds)). What remains assumed for the rounds is the
opening of the committed columns (WHIR and the jagged reduction, with the summand of the
zerocheck), Fiat–Shamir, and that the rows of the model are the committed trace of the chip.

```sh
make check-hash-precompiles
make check-hash-precompiles-sample
make check-hash-precompiles-negative
```

The first target is part of `make check`. [check.py](check.py) compiles two drivers into a
temporary copy of the pinned `zkm-core-machine`, compares the
[generated modules](Generated) byte for byte and compares the source text of the byte
table with its digest. Use `--write` when reviewing an update. The other two targets are part
of `make check-all`. The second evaluates the premises of the theorems on a
[real trace](#real-trace). [negative.py](negative.py) changes the Rust chips and the Lean
definitions and statements and requires the intended theorem to fail. It also changes the
zerocheck slot of the Keccak layers at three places and requires the digests to report each.

## Extraction

The [chip driver](extractor/chips.rs) takes the chips from `MipsAir::chips()` and runs
their `eval` with the symbolic builders of the machine, as for the
[Poseidon2 precompile](../Poseidon2/README.md#extraction), with the same printer. It
requires that the chips have no preprocessed columns, no extension constraints and no
lookup of global scope, and that they are the only chips with PrecompileChain lookups.

| Chip | Main columns | Constraints |
| --- | ---: | ---: |
| ShaExtend | 166 | 78 |
| ShaExtendControl | 7 | 3 |
| ShaCompress | 249 | 445 |
| ShaCompressControl | 75 | 5 |
| KeccakSponge | 1709 | 1607 |
| KeccakSpongeControl | 1102 | 490 |

The proofs name columns by number. Every use of a column is tied to the extraction by an
equality of the constraints or of the lookups that the kernel checks, such as
`extend_constraints`, `compress_constraints` and `control_sends`.

## Functions

| Function | Definition | Published vectors, evaluated by the kernel |
| --- | --- | --- |
| Compression of SHA-256 | [Lib/Sha256.lean](../../../../Lib/Sha256.lean) | FIPS 180-4: the empty message, `abc` and the two-block message |
| Message schedule | `schedule` in [Extend.lean](Extend.lean) | FIPS 180-4 example: words 16 to 19 and 63 for `abc` |
| Compression with a given schedule | `compressWords` in [Compress.lean](Compress.lean) | FIPS 180-4: the digest of `abc` |
| Keccak-f[1600] and the sponge | [Keccak.lean](Keccak.lean) | The permutation of zero, SHA3-256 of the empty message and of `abc`, SHA3-224 of `abc` and of 200 bytes `A3`, Keccak-256 of the empty message |

[`sha_compress_block`](../../../../Claims/Hash.lean) states that the FIPS compression of a
block is `compressWords` with the `schedule` of its sixteen words. The chips work on words.
The order of the bytes in a word, the padding and the initial state belong to the guest
program.

## Model

A [`Shard`](Shard.lean) holds the rows of the six chips.

- `Valid` says that every row satisfies the extracted constraints, that every byte lookup
  with nonzero multiplicity is a row of the byte table, and that 36 times the number of
  rows is below the characteristic. The table `ByteRow` in [Bytes.lean](Bytes.lean) is a
  reviewed hand model of the pinned
  [byte table](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/core/machine/src/bytes/mod.rs#L45-L107)
  and range table.
- `Balanced` says that every PrecompileChain message has the same total multiplicity on
  both sides, in the field. Messages are compared as sequences continued with zeros, since
  the fingerprint reads a missing value as zero. This is the form in which
  [`core_local_padded`](../../../../Claims/CoreBalance.lean) bounds unbalanced lookups. The
  kind has messages of 5, 38, 106 and 108 values. The leading syscall number and the tag of
  the Keccak chips keep them apart.
- `Consistent` is the [history of one memory](../../../../Lib/Memory.lean) for a list of
  accesses. An access carries the shard, the clock, the address and the four limbs of its
  Memory messages. `Recorded` says that the accesses of the hash rows are in the list.
- `Stored xs init t a x` says that the word at address `a` is `x` just before time `t`.
  [`hash_stored`](../../../../Claims/Hash.lean) shows that it is unique.

## Theorems

All claims are in [Claims/Hash.lean](../../../../Claims/Hash.lean).

| Claim | Result |
| --- | --- |
| `hash_messages` | The Memory, Syscall and PrecompileChain messages of a row of each chip: addresses, times, values and multiplicities. |
| `hash_pointers` | The pointers of a SHA-256 call are multiples of four and their words lie between `0x10000` and `0x7F000000`. |
| `hash_history` | A balanced Memory bus with times in range gives `Consistent`. The accesses of the hash chips are later than their predecessors by their own constraints. |
| `sha_extend_row` | A real ShaExtend row writes `w[i-16] + s0(w[i-15]) + w[i-7] + s1(w[i-2])` modulo `2^32` for the words that it reads. |
| `sha_extend_call` | After a call at clock `c`, at `c + 48`, the 64 words at the pointer are the schedule of the 16 words stored there at `c`. |
| `sha_compress_call` | After a call at clock `c`, at `c + 2`, the eight words at the state pointer are the compression of the eight words stored there at `c` with the 64 words at the other pointer. |
| `keccak_sponge_call` | After a call at clock `c`, at `c + 2`, the 16 words at the output pointer are the first 16 words of the sponge over the blocks of 36 words at the input pointer. The word after the output holds 36 times the number of blocks, which is positive, and the input does not wrap. |
| `keccak_sponge_call_layers` | The same, with `Layered` replaced by acceptance of the layered sumchecks off their bad set, true openings and at most `2^18` worker rows ([Keccak rounds](#keccak-rounds)). It is in [Claims/KeccakLayers.lean](../../../../Claims/KeccakLayers.lean). |

The chain is proved complete and not assumed. From the message of the control row each
balanced message leads to one further row: 48 rows with indices 16 to 63 for SHA_EXTEND, 80
rows for SHA_COMPRESS, six rows for each permutation, and one control row for each block of
the sponge. A chain of blocks that never ends or that runs around the field needs more rows
than `Valid` allows.

## Keccak rounds

Ziren proves the rounds of Keccak-f in two parts.

- **In the AIR.** The constraints of KeccakSponge only make the 1600 state bits and the six
  row flags Boolean, with at most one flag. Its lookups hand the state from row to row. The
  constraints and lookups of KeccakSpongeControl read the input and its length, add the
  input to the state, chain the blocks and write the output. The theorems derive all of
  this from the extraction.
- **In the layered sumchecks.** That the output limbs of a worker row are the state after
  its four rounds is not a constraint. The
  [layered argument](https://github.com/ProjectZKM/Ziren/blob/bf38a7e3c4427674ecac294372bd715228900a91/crates/pcs/src/keccak_layers/mod.rs)
  of the shard proves it with twelve sumchecks and a binding slot of the zerocheck.
  `keccak_sponge_call` takes it as the premise `Layered`: for each worker row with flag `i`,
  the 100 output limbs are those of rounds `4 i` to `4 i + 3` of the state bits.

The second part is modelled and proved as follows. The claims are in
[Claims/KeccakLayers.lean](../../../../Claims/KeccakLayers.lean).

| Step | Files | Result |
| --- | --- | --- |
| Layer maps | [Layers.lean](Layers.lean) | A reviewed hand model of `layer_outputs_with`, `layers()`, the degrees and the weights. `check.py` compares the digests of the pinned Rust lines (`LAYERS`). |
| Verifier | [Verifier.lean](../../../../Composition/Ziren/KeccakLayers/Verifier.lean) | A reviewed hand model of `verify_with`: one step for the first `γ`, then for each layer 18 rounds and one step for its values and the next `γ`, 229 challenges in all. The in-circuit verifier has the same steps. |
| Algebra | [LayerRounds.lean](LayerRounds.lean) | `keccak_layer_rounds`: on zeros and ones with the flags one-hot at `i`, parity, theta and chi of round `t` compute round `4 i + t` of `Keccak.round`, and the twelve layers compute rounds `4 i` to `4 i + 3`. |
| Soundness | [Soundness.lean](../../../../Composition/Ziren/KeccakLayers/Soundness.lean) | `keccak_layers_count`, `keccak_layers_bad`, `keccak_layers_sound`: from output limbs at the LogUp point `ζ` that are not the limbs of the true first layer, every adaptive prover ends with true claims on at most `20114·|F|^228` of the `|F|^229` challenge vectors. Off the named bad set the limbs are true. |
| Binding | [Binding.lean](../../../../Composition/Ziren/KeccakLayers/Binding.lean), [Sponge.lean](../../../../Composition/Ziren/KeccakLayers/Sponge.lean) | `keccak_slot_count`, `keccak_slot_sound`: a reviewed hand model of the slot that `ZerocheckBinding` and the shard verifier add to the zerocheck. `check.py` compares the digests of these Rust lines and of the row bound of the worker chip (`SLOT`). The zerocheck with the slot `γ_B` binds the final claims and the GKR openings, losing at most 1605 more challenges. `keccak_zeta_count`: a wrong limb of some row hides at `ζ` for at most `18` coordinates. `keccak_layered`: these give `Layered`. |

The twelve layers lose 99 for the first `γ`, `deg + 1` for each round of a layer of degree
`deg` (chi 4, theta 3, parity 5: 1080 in all), and `n - 1` for the `γ` after a layer with `n`
values except the last (18935). With the slot and the LogUp point the sum is
`20114 + 1605 + 18 = 21737`, about `2^14.4`. Over the KoalaBear quintic extension of about
`2^154.9` elements this is `2^-140.5`, the estimate of the reviews; `keccak_layers_quintic`
proves the bound `2^-140` for the layers.

Binding to the trace is where a gap would hide. The model has one committed table of the
worker chip (`workerTable`): row `n` of the shard at the Boolean point whose coordinate `k` is
bit `k` of `n`, zero past the last row. The LogUp openings of the output limbs, the layers
and the slot all read it with this order: `Points are LSB first` in the layers, and the
zerocheck compares both the GKR point and `r_K` as `eq#(low 4 coordinates, r₀)` times `eq` of
the reversed remaining coordinates (`recompute_zerocheck_rlc_eval_host`, `final_value` in
`binding.rs`), the slot padded with zeros. The layers read the first 18 coordinates. The
shard verifier rejects a chip of `2^18` rows or more, so every row lies in those coordinates,
and the opening over the whole cube is `high_scale(ζ)` times the extension over them
(`cubeExt_pad`). The verifier requires `high_scale(ζ)` to be nonzero. The columns are
those of the extraction: `columns.rs` asserts that the state bits, flags and output limbs
start at columns 0, 1600 and 1606. Padding rows are rows of the table like the others: a row
without a flag is not claimed, and a row past the end is zero, which the layers map to zero.
The final claims are the 1606 columns from column 0 (`BOUND_COLUMNS`), the openings of the
output limbs the 100 columns from 1606 (`keccak_out_at_zeta`).

What `keccak_layered` still assumes:

- **Openings.** The zerocheck model of [Zerocheck.lean](../../../../Composition/Ziren/Soundness/Zerocheck.lean)
  ends with "the last claim is the summand at the final point" and takes the degrees and the
  true sum of its summand as premises. That the true values `Vz` and `Ĉ` of the model are the
  extensions of `workerTable` is a premise (`truthV`, `truthC`). WHIR and the jagged reduction
  are not composed.
- **Fiat–Shamir.** The counts are for uniform challenges; each prover message may depend on
  the earlier challenges only. `ZetaBad` is counted for a uniform point; in the verifier `ζ`
  consists of fixed challenges of LogUp-GKR (`gkr_point_sound`), and that composition is not
  done here.
- **The trace.** That the rows of the `Shard` are the committed rows of the chip, in order.
- **Zero knowledge.** Only plain shards: the shard verifier refuses the worker chip in a
  zero-knowledge shard.

## Real trace

The [sample driver](extractor/sample.rs) runs the pinned executor on a program with one
call of each syscall and prints the 144 rows that the pinned chips generate. The theorem
`sample_premises` in [Premises.lean](../HashSample/Premises.lean) evaluates all premises of the call
theorems on them in the kernel, among them `Layered` on the twelve worker rows. The
evaluation takes minutes, so the modules are outside the default build and the theorem is
not a claim. It is a test: the premises can hold together, and the hand-written round
function agrees with the trace generator on these rows. It says nothing about other programs.

### Restoring the sample module

Git omits only the sample module `HashSample/Generated.lean`. Run
`make check-hash-precompiles-sample` to restore it and check its premises.
The default Lake libraries exclude `HashSample`. The ordinary proof build needs
no hash extraction. To evaluate the sample after setting up Lake packages,
run the following commands from the repository root.

```sh
python3 Projects/Ziren/ZkmCoreMachine/Hash/check.py --restore-sample
lake build +Projects.Ziren.ZkmCoreMachine.HashSample.Premises
python3 Projects/Ziren/ZkmCoreMachine/Hash/test_sample_cache.py -v
```

`SAMPLE_PIN` in [manifest.py](../../../../tools/generated/manifest.py) pins
the sample. The cache key binds the input files, the Ziren revision, the
Plonky3 extractor, the archive and Cargo lock digests, the Lean and Rust pins, and the reported
Python, Cargo and rustc versions. A cold restore runs the pinned Rust sample
driver and needs the Ziren archive and Cargo dependencies, or access to
fetch them. A warm restore checks the installed Rust versions and reads
`.work/hash-sample/<key>/{rows.txt,receipt.json}`. It validates the six table
shapes, renders the 144 rows again and compares the resulting Lean bytes
with the pinned digest. Missing or corrupt entries trigger regeneration.
A changed input runs Rust again, and other rows than the pinned ones stop the
restore, like a toolchain that differs from the pinned one. A matching destination retains its modification time.

The cache stores data for the sample. A hit does not establish that a fresh
Rust invocation produced those rows, or that Lean checked the premises.
The default `check.py` invocation always runs both Rust drivers, checks the
six chip modules and refreshes the sample cache. It restores an absent
sample and rejects an unexpected local edit. The explicit `--write` review
mode can change generated files and does not seed the verified cache.

## Premises and limits

- **Keccak rounds.** `keccak_sponge_call` assumes `Layered`. `keccak_sponge_call_layers`
  derives it from the layered sumchecks and assumes the openings, Fiat–Shamir and the
  identification of the rows with the committed trace ([Keccak rounds](#keccak-rounds)).
- **Byte table.** That active byte lookups are rows of the table is the soundness of the
  Byte bus. It is a premise.
- **Balance.** The balance of the PrecompileChain bus and of the Memory bus are premises.
- **Other accesses.** `sha_extend_call` needs that during its 48 ticks only its own rows
  access the 64 words (`ExtendQuiet`), since a row reads words that earlier rows wrote. The
  other two calls read at one tick and write at the next and need no such premise.
- **Syscall.** A control row receives the syscall message with its pointers. That the CPU
  sends it for the instruction is not proved. `keccak_sponge_call` needs that two calls at
  one shard and clock have the same pointers (`OneCall`).
- **Clock.** The clock of a call leaves room for its ticks below the characteristic.
- **Initial memory.** The SHA-256 calls need one initial cell for each address.
- **Completeness.** Nothing says that every call of the executor has satisfying rows.
- The extraction trusts the Rust printer and the symbolic builders. The C++ trace path
  behind the `sys` feature is not covered.
