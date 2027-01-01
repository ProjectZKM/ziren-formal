# Direct ZKM verifiers for Metis

The [public interface](../../Claims/MetisVerifier.lean) covers Groth16 and Plonk in [zkm-contracts v2.1.0](https://github.com/ProjectZKM/zkm-contracts/tree/a939b965ea4da3251685307c734cae123d19ccf7/contracts/src/v2.1.0). Both pinned Metis revisions refer to this commit. The [Rust dependency](../ZirenMetis/Bridge/pins.py) is [Ziren v2.2.2](https://github.com/ProjectZKM/Ziren/tree/e19220def7bf0619e6053d8f69a4fc3f4763284c). These are source and artifact pins. They do not identify an active deployment.

## Release correspondence

The full SHA-256 digests of the bundled `groth16_vk.bin` and `plonk_vk.bin` match the corresponding Solidity `VERIFIER_HASH()` constants. The first four bytes select the wrapper. The third public input is the recursion root interpreted as a big-endian integer.

| Source of the recursion root | Value |
|---|---|
| `VK_ROOT()` in both released wrappers | `0x00733860cb7108cda67a8bc36a4826da8d62fbc26f7a94d87ef8ed3237c3d39e` |
| `crates/verifier/bn254-vk/vk_root.bin` in Ziren v2.2.2 | `0x00e57ad05d9590202a6fad7018ae6b2a7a596262474ed35f60969bc842013cd5` |

**The third inputs differ.** The checker reconstructs both values from their respective archives. Lean proves that they are distinct and each is below the BN254 scalar modulus. For the same aggregation key and SHA-256 bytes, the model's three public inputs agree exactly when the roots agree. This is a statement about the published files. A production run also depends on the installed proving artifacts and the verifier selected by the settlement route.

The released [Groth16](https://github.com/ProjectZKM/zkm-contracts/blob/a939b965ea4da3251685307c734cae123d19ccf7/contracts/src/v2.1.0/ZKMVerifierGroth16.sol#L25-L69) and [Plonk](https://github.com/ProjectZKM/zkm-contracts/blob/a939b965ea4da3251685307c734cae123d19ccf7/contracts/src/v2.1.0/ZKMVerifierPlonk.sol#L25-L72) wrappers read their own constants. The pinned Rust verifier reads the bundled [root bytes](https://github.com/ProjectZKM/Ziren/blob/e19220def7bf0619e6053d8f69a4fc3f4763284c/crates/verifier/src/lib.rs#L36-L41) for its [Groth16](https://github.com/ProjectZKM/Ziren/blob/e19220def7bf0619e6053d8f69a4fc3f4763284c/crates/verifier/src/groth16/mod.rs#L99) and [Plonk](https://github.com/ProjectZKM/Ziren/blob/e19220def7bf0619e6053d8f69a4fc3f4763284c/crates/verifier/src/plonk/mod.rs#L73) public inputs.

## Proof scope

1. [The wrapper model](Model.lean) checks the proof prefix and projects each backend call. Groth16 selects `0x54ee6d74`, decodes the first eight words of a sufficiently long suffix and succeeds on a normal void return. Plonk selects `0x81601ff9`, passes the full suffix and requires the backend's 864-byte size check and a true return. A short prefix or a failed backend call reverts. The [SDK framing](https://github.com/ProjectZKM/Ziren/blob/e19220def7bf0619e6053d8f69a4fc3f4763284c/crates/sdk/src/proof.rs#L143-L160) result assumes a nonempty decoded proof and the corresponding bundled hash.
2. [The Metis composition](../../Composition/Metis/Verifier.lean) connects the aggregation key and the exact [28 + 4 words](../../Composition/Metis/README.md) to the three public inputs. The first input is the big-endian aggregation key. The second takes the low 253 bits of SHA-256 over all 1,024 bytes. The [outer packing proof](../Ziren/ZkmRecursionGnark/Proofs/Packing.lean) gives the same value by packing the 32 digest bytes. The hash primitive is a parameter. This comparison uses the ordinary [SHA-256 path](https://github.com/ProjectZKM/Ziren/blob/e19220def7bf0619e6053d8f69a4fc3f4763284c/crates/primitives/src/io.rs#L72-L79) and excludes IMM and Shrink.
3. The final verifier gate observes the latest Accepted endpoint under previously established route, publication and state guards. The adapter can return false on a configuration mismatch or revert on verifier failure. Both cases restore the prior endpoint in the shared execution model. A true response commits the selected post-state. The conditional journal theorem uses `Metis.Bridge.from_verifier` under an approved aggregation key and an explicit issuance premise for the **contract root**.

The extraction checks pinned constants, selected syntax and input order. The wrapper and adapter control flow are reviewed projections. ABI decoding, SHA-256, arithmetic verification inside each backend, successful code deployment, route configuration, the existence of an issued journal and finality remain separate obligations. The [native tests](NATIVE.md) exercise published fixtures and observe the Metis call interface. A positive run with a stubbed terminal call supplies no evidence of a production Metis proof.

## Reproduction

Run `make check-zkm-contracts` to compare the [release module](Release.lean) against both archives and the [native lock](native.lock.json), run 12 source controls and audit all 19 named theorems with `#print axioms`. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. Use `python3 Projects/ZkmContracts/check.py --write` only to regenerate the release module after reviewing new pins. Run `make check-zkm-contracts-native` for the independent Foundry suites.
