# ZKM v2.1.0 and Metis verifier interoperability

Run the native check from the repository root on Linux x86-64 with Python 3.12,
curl and Forge 1.5.0 at commit `1c57854462289b2e71ee7654cd6666217ed86ffd`.

```sh
python3 Projects/ZkmContracts/native.py
```

[The lock](native.lock.json) pins two revisions of `ProjectZKM/ziren-metis`,
their common `ProjectZKM/zkm-contracts` gitlink at
`a939b965ea4da3251685307c734cae123d19ccf7`, and its `forge-std` dependency.
The contracts repository is now `ProjectZKM/ziren-contracts`. The lock downloads
from `repo` and compares the Metis submodule URL with the earlier name in `submodule`.
Source archives and solc binaries are cached by revision or release name in
`.work/sources`. Each run checks SHA-256 digests and builds in a temporary
directory. The two Metis revisions share byte-identical adapter sources,
deployment helper, test inputs and selected tests. The script checks both
sets of bytes and compiles the copy from `f7505ad2109c` once.

Source archives contain submodule paths and URLs. The gitlink commit IDs
come from GitHub Git trees. The default run checks the recorded IDs against
the pinned dependency revisions. To refresh this evidence from the public
trees without running Forge, use

```sh
python3 Projects/ZkmContracts/native.py --sources-only --verify-gitlinks
```

Omit `--verify-gitlinks` for an offline source check with a populated cache.
Checking the deployed getters requires the full native run.

## Execution and observations

The ZKM build uses solc 0.8.20 targeting Shanghai. The Metis build uses
solc 0.8.30 targeting Prague. Both enable the optimizer with 200 runs.
[The harness](Interop.t.sol) deploys the first build's creation bytecode
locally in the second build's EVM. Source pragmas stay intact. The test
runner checks the names and successful outcomes of all 23 tests.

| Suite | Tests | Observation |
| --- | ---: | --- |
| Upstream Groth16 and Plonk | 5 each | The original proofs verify against their own 12-byte public values. The upstream rejection cases run unchanged. |
| Upstream Metis adapter | 9 | Configuration vectors, deployment input, public values and refusal paths, including tests using the upstream `OneProofVerifier` double. |
| Real calls | 2 | Both wrappers report the locked version, verifier hash and VK root. The adapter returns false for length or configuration mismatch. It propagates wrong-selector and proof rejection errors from the live wrappers. |
| Conditional success | 2 | A test stub gives the terminal `Verify` self-call its successful result. The real adapter and wrapper execute the rest of the path and the adapter returns true. |

For each backend the adapter receives 28 words (896 bytes), including the
deployed configuration hash at word index 2. Its `verifyProof` call must
carry the configured aggregation key, the 28 words followed by the range,
DA, signature and configuration commitments (1024 bytes total), and the
original proof. The four-byte selector must equal the leading bytes of
`VERIFIER_HASH`. The wrapper's `Verify` call must carry the proof body
and three public inputs in order — the key, the low 253 bits of the
big-endian SHA-256 digest of those 1024 bytes, and `VK_ROOT`. Both vectors
exercise a nonzero discarded prefix. The call expectations supply the full
ABI encodings to Foundry, whose matcher also accepts trailing bytes.

## Scope

The adapter scenarios use a synthetic configuration and the fixture key
in the aggregation-key slot. The original proofs cover only their upstream
12-byte values. With the constructed 1024-byte journal, both real backends
reject those proofs. Positive Metis results are conditional on the stubbed
terminal call. This suite establishes interface behavior on specific
vectors. It makes no claim about an SDK-generated Metis proof, agreement
with another release's verification material, a deployed network, or
cryptographic soundness.
