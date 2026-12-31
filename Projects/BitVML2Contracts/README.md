# Stake authorization and accounting

The target is [StakeManagement.sol, lines 59–74](https://github.com/GOATNetwork/bitvm-L2-contracts/blob/3fff0bc2aa2bf791a91fca0a3c4f0a695eee0a24/src/StakeManagement.sol#L59-L74) in `GOATNetwork/bitvm-L2-contracts`. We study one operator with total stake `T`, locked stake `L` and request `a`. Inputs are unsigned 256-bit integers with `L ≤ T`.

| Entry | Necessary and sufficient conditions for success | New lock |
|---|---|---|
| `lockStake` | Caller is the operator or gateway, and `L + a ≤ T` | `L + a` |
| `unlockStake` | Caller is the gateway | `max(L − a, 0)` |

[Proofs.lean](Proofs.lean) proves both result equations, rollback of the observed lock on failure and the bound on the post-state. Induction extends the bound to any finite history of these calls at fixed total stake. The model compares addresses only for equality and allows the operator and gateway to coincide.

## Evidence

* **Solidity.** [sources.py](sources.py) verifies the source archives and compiler by SHA-256 and checks the two top-level dependencies against [foundry.lock](https://github.com/GOATNetwork/bitvm-L2-contracts/blob/3fff0bc2aa2bf791a91fca0a3c4f0a695eee0a24/foundry.lock). The build includes the five production files needed by this harness, forge-std and the pinned OpenZeppelin dependencies. It retains solc 0.8.28, the IR pipeline and 100 optimizer runs. The isolated profile fixes Prague, disables FFI and has no RPC settings.
* **Typed AST.** [extract.py](extract.py) follows declaration IDs, translates guards, checked arithmetic, branches and the single operator-indexed write, and checks the shape of the final event. It erases event payloads and revert messages. The check compares regenerated [programs](Extracted.lean) byte for byte. Changing the arithmetic or caller condition in the AST invalidates the proof. An unsupported comparison stops extraction.
* **Lean.** [Semantics.lean](Semantics.lean) interprets this restricted language over natural numbers with overflow and underflow checks. Revert is represented by `none`, with rollback defined by `afterCall`. The audit checks five proofs against the standard axiom allowlist. The extractor, its mapping of storage slots and Solidity evaluation rules remain trusted.
* **Yul and bytecode.** [check.py](check.py) checks the SHA-256 digests of optimized Yul and runtime bytecode for `StakeManagement` before and after symbolic execution. The digests establish reproducibility. Equivalence across compiler stages and refinement of EVM execution to the Lean model remain open.
* **Local execution.** [Stake.t.sol](Stake.t.sol) creates the actual `UpgradeableProxy`, `StakeManagement` and `PegBTC` in memory. Each case mints, approves, deposits and locks `min(initial, total)` through public methods, covering every legal pair of balances. It checks the call result, total and locked stake, a second operator's lock and token custody. Foundry fuzzes each entry for 256 input triples with three caller roles. Halmos symbolically executes a single request after setup with three full-width inputs and a caller derived from the low 160 bits of a fourth input. The runner requires a nonempty set of normally terminating harness paths, with no blocked paths, bounded loops or counterexamples. A rejected request is checked using the return status of its low-level call.

The EVM checks use a fixed gateway, operator, token and proxy configuration. They rely on the execution tools, caller impersonation, solver and storage abstractions. No chain access is required. The scope excludes proxy upgrades, event correctness, gas exhaustion, arbitrary token implementations, slashing, withdrawals and other gateway operations.

## Reproduction

Use Linux x86-64, Python 3.12, curl, Lean 4.35.0 and [Forge 1.5.0](https://github.com/foundry-rs/foundry/commit/1c57854462289b2e71ee7654cd6666217ed86ffd) on `PATH`. From the repository root run

```sh
python3.12 -m venv .work/solidity-env
. .work/solidity-env/bin/activate
python -m pip install -r Projects/BitVML2Contracts/requirements.txt
make -C Projects/BitVML2Contracts check
```

The first run caches verified inputs in `.work/solidity/downloads`. Each run builds in a new temporary directory. The Python lock pins Halmos 0.3.3 and Z3 4.12.6. For an offline audit of the checked-in Lean programs alone, run `make -C Projects/BitVML2Contracts proof`.

## Execution semantics roadmap

The following options were assessed from their published interfaces. They are outside the checks above.

1. [Kontrol](https://github.com/runtimeverification/kontrol/tree/1ba255027b2ca7fe4c4f7908c8cc49e7d34219ef) combines Foundry with [KEVM](https://github.com/runtimeverification/evm-semantics/tree/fbb2edbb8e84bb05b6ba7a255ce1f44f76051ad1). A separate proof would connect proxy dispatch and the delegated storage updates to the result equations. The first obligation is to match the compiler target, proxy storage layout and caller semantics in K.
2. [Clear](https://github.com/NethermindEth/Clear/tree/6ef2e7eda01080e5d5fd7474354c1a71adab5071) supplies a Yul verification condition generator and a Lean 4.9.1 framework. An isolated port could use the optimized lock and unlock blocks with explicit assumptions about their incoming stack and storage.
3. [EVMYulLean](https://github.com/NethermindEth/EVMYulLean/tree/047f63070309f436b66c61e276ab3b6d1169265a) provides EVM and Yul semantics on Lean 4.22.0. Its [documented Yul limitations](https://github.com/NethermindEth/EVMYulLean/blob/047f63070309f436b66c61e276ab3b6d1169265a/README.md#limitations-of-the-yul-semantics) include `create`, `extcodesize` and `codecopy`, all present in the optimized proxy artifact. A proof starting from initialized storage would need a separate initialization argument. Both Lean integrations require toolchain alignment and an explicit relation between storage and the source projection.
