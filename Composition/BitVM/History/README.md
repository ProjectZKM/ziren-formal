# Offline history replay

The first supported profile is a single graph and a single operator in local Foundry. A test deploys the pinned proxies, records the light client fixtures and starts with empty Gateway records and a registered, fully locked operator. It captures thirteen calls including a signed Gateway unlock, an excessive withdrawal, a valid withdrawal, relocking and a second rejected withdrawal. The final call proceeds with the original graph.

## Running the comparison

From the repository root with the [contract prerequisites](../../../Projects/BitVML2Contracts/README.md) installed, run

```sh
make check-settlement
lake env python3 Composition/BitVM/History/replay.py .work/bitvm-foundry.json
```

The first command creates the history and verifies the comparison, the first-difference control and thirteen incomplete or unsupported input controls. The second reads the saved artifact offline. It requires the built execution modules. A match exits 0, a mismatch exits 1 with the first differing call and fields, and unknown evidence exits 2. Toolchain errors fail the check.

## Evidence and trust

[Capture.sol](Capture.sol) reads the implementation code hashes through the EIP-1967 slots and observes both proxies and the token after each call. It has no access to the model. The reviewed [input profile](inputs.json) retains the deployment, prestate, fixture assumptions, ordered calls and calldata hashes, without any poststate or success bits. A changed deployment, fixture or call sequence requires separate review. The checker never regenerates this profile.

| Record | Meaning |
|---|---|
| binding | Local chain ID, source revision, proxy addresses, implementation code hashes, token identity and operator |
| initial | Withdrawal and peg-in status, stake, lock, custody, operator wallet and Gateway wallet |
| evidence | Fixed graph fixture, recorded headers, valid committee, registration, elapsed response window and exact token |
| calls | Zero-based execution order, local block number, call name, amount, sender, target, calldata hash and independent observations |
| observed | Success bit followed by the same seven fields as the initial observation |

[The Lean runner](../../../tests/BitVMHistory.lean) starts from the reviewed prestate. It uses the fixture interpretation of transaction identities and external checks. The unlock command executes two atomic actions, the Gateway entry and a call from the Gateway to StakeManagement. Each next state comes solely from execution. The adapter trusts the mapping from these exact calldata hashes to commands and the fixture evidence. It does not parse arbitrary transaction bytes.

Block numbers here are local test heights. The indices order calls in a Foundry test. They are not transaction indices in a canonical block. This profile cannot certify a production trace. A production adapter would need an authorized historical export, independently verified proxy versions at each height, a prestate anchored to a block hash, ordered transactions and nested calls, and evidence for external effects, finality and any intervening state changes. Unsupported profiles return `Unknown`.
