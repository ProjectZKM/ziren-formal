# Stake authorization and accounting

The target is `StakeManagement` in `GOATNetwork/bitvm-L2-contracts`. The [single-operator model](#lock-and-unlock-at-fixed-total-stake) covers `lockStake` and `unlockStake` at fixed total stake. The [lifecycle model](#stake-lifecycle) covers all eight state-changing entries over the full storage, including deposits, withdrawals and slashing.

## Lock and unlock at fixed total stake

The source is [StakeManagement.sol, lines 59–74](https://github.com/GOATNetwork/bitvm-L2-contracts/blob/3fff0bc2aa2bf791a91fca0a3c4f0a695eee0a24/src/StakeManagement.sol#L59-L74). We study one operator with total stake `T`, locked stake `L` and request `a`. Inputs are unsigned 256-bit integers with `L ≤ T`.

| Entry | Necessary and sufficient conditions for success | New lock |
|---|---|---|
| `lockStake` | Caller is the operator or gateway, and `L + a ≤ T` | `L + a` |
| `unlockStake` | Caller is the gateway | `max(L − a, 0)` |

[Proofs.lean](Proofs.lean) proves both result equations, rollback of the observed lock on failure and the bound on the post-state. Induction extends the bound to any finite history of these calls at fixed total stake. The model compares addresses only for equality and allows the operator and gateway to coincide.

## Stake lifecycle

The [lifecycle semantics](Lifecycle/Semantics.lean) keeps the four mappings, both address slots and the initialization flag of [StakeManagement.sol](https://github.com/GOATNetwork/bitvm-L2-contracts/blob/3fff0bc2aa2bf791a91fca0a3c4f0a695eee0a24/src/StakeManagement.sol). The token is an external state machine, and None covers both a revert and a returned `false`. Write `T` and `L` for the stake and the lock of the affected operator and `a` for the amount. In a state with `L ≤ T < 2^256` for every operator, [Results.lean](Lifecycle/Results.lean) proves these equations.

| Entry | Necessary and sufficient conditions for success | Post-state |
|---|---|---|
| `initialize` | Not yet initialized, token and gateway nonzero | Both addresses set, once |
| `stake` | The token pull from the caller succeeds and `T + a < 2^256` | Caller's `T + a` |
| `unstake` | `L + a ≤ T` for the caller and the token transfer to the caller succeeds | Caller's `T − a` |
| `lockStake` | Caller is the operator or gateway, and `L + a ≤ T` | `L + a` |
| `unlockStake` | Caller is the gateway | `max(L − a, 0)` |
| `slashStake` | Caller is the gateway, `a ≤ T` and the token transfer to the gateway succeeds | `T − a` and `max(L − a, 0)` |
| `registerPubkey` | Caller has no key, the key has no owner, the prefix is 2 or 3 and the signature check passes | Both key maps set |
| `unregisterPubkey` | Caller has a key and `L = 0` | Both key maps cleared |

`lock_agrees` and `unlock_agrees` connect the second model to the first. [Invariants.lean](Lifecycle/Invariants.lean) and [Accounting.lean](Lifecycle/Accounting.lean) prove the following results for finite histories of successful and reverted calls, with any entry, caller and arguments.

* **Backing.** `locked_le_total` gives `L ≤ T` for every operator, starting from blank storage. The token and the actions of other token holders are arbitrary.
* **Isolation.** A call changes the stake, lock and key of one operator only. That operator is the caller of `stake`, `unstake`, `registerPubkey` and `unregisterPubkey`, and the argument of the other three operator entries.
* **Accounting.** `accounting_step` equates the change of the sum of all recorded stakes with the change of the contract's token balance. `accounting_history` equates the final sum with the initial sum plus successful deposits minus successful withdrawals and slashes. The sum ranges over all 160-bit addresses.
* **Coverage.** After deployment, `stake_covered` bounds each recorded stake by the tokens held. `configuration_fixed` shows that later calls cannot change the token or the gateway.
* **Keys.** `registry_inverse` proves that the two key maps are inverse on nonzero addresses and keys. The Gateway uses the second map to select the operator to slash.

### Premises

* **Caller.** Histories use nonzero 160-bit callers other than the contract itself. The extractor admits external calls only to the stake token, so the source never calls its own entries.
* **Exact token.** `accounting_step`, `solvent` and `stake_covered` assume that a successful transfer between distinct accounts moves exactly the requested amount. `accounting_history` counts requested amounts and holds for every token.
* **Passive parties.** Coverage also assumes that other parties cannot lower the token balance of the contract. Donations are allowed.
* **No reentrancy.** The type of the token gives it no access to the contract storage. PegBTC makes no callbacks. A token with callbacks falls outside the proofs.
* **Signature.** The result of `BtcUtils.verifyBtcSignature` is a Boolean input. The extractor checks the digest, key and signature arguments.

[Example.lean](Lifecycle/Example.lean) constructs a token that satisfies the assumptions and a history of eight steps with a deposit, a lock, a rejected withdrawal, a slash, a withdrawal and a donation. The [fee token test](Lifecycle.t.sol) shows that the exact transfer assumption is needed. Two records of 10 are then backed by 18 units, and the second withdrawal reverts.

## Evidence

The first five items describe the single-operator model. The last item gives the additions for the lifecycle.

* **Solidity.** [sources.py](sources.py) verifies the source archives and compiler by SHA-256 and checks the two top-level dependencies against [foundry.lock](https://github.com/GOATNetwork/bitvm-L2-contracts/blob/3fff0bc2aa2bf791a91fca0a3c4f0a695eee0a24/foundry.lock). The build includes the five production files needed by this harness, forge-std and the pinned OpenZeppelin dependencies. It retains solc 0.8.28, the IR pipeline and 100 optimizer runs. The isolated profile fixes Prague, disables FFI and has no RPC settings.
* **Typed AST.** [extract.py](extract.py) follows declaration IDs, translates guards, checked arithmetic, branches and the single operator-indexed write, and checks the shape of the final event. It erases event payloads and revert messages. The check compares regenerated [programs](Extracted.lean) byte for byte. Changing the arithmetic or caller condition in the AST invalidates the proof. An unsupported comparison stops extraction.
* **Lean.** [Semantics.lean](Semantics.lean) interprets this restricted language over natural numbers with overflow and underflow checks. Revert is represented by `none`, with rollback defined by `afterCall`. The audit checks five proofs against the standard axiom allowlist. The extractor, its mapping of storage slots and Solidity evaluation rules remain trusted.
* **Yul and bytecode.** [check.py](check.py) checks the SHA-256 digests of optimized Yul and runtime bytecode for `StakeManagement` before and after symbolic execution. The digests establish reproducibility. Equivalence across compiler stages and refinement of EVM execution to the Lean model remain open.
* **Local execution.** [Stake.t.sol](Stake.t.sol) creates the actual `UpgradeableProxy`, `StakeManagement` and `PegBTC` in memory. Each case mints, approves, deposits and locks `min(initial, total)` through public methods, covering every legal pair of balances. It checks the call result, total and locked stake, a second operator's lock and token custody. Foundry fuzzes each entry for 256 input triples with three caller roles. Halmos symbolically executes a single request after setup with three full-width inputs and a caller derived from the low 160 bits of a fourth input. The runner requires a nonempty set of normally terminating harness paths, with no blocked paths, bounded loops or counterexamples. A rejected request is checked using the return status of its low-level call.

* **Lifecycle.** [lifecycle.py](lifecycle.py) reads the list of state-changing entries from the ABI and translates every statement except the final event, whose name and arguments it checks. The check compares the [generated programs](Lifecycle/Extracted.lean) byte for byte. The [controls](controls.py) change the typed AST in 13 ways, and each change must fail inside the result theorem of its entry. Ten unsupported inputs, including a new entry, an unchecked block and an ignored token result, must stop extraction. The audit covers 24 theorems. [Lifecycle.t.sol](Lifecycle.t.sol) runs the actual proxy, contract and PegBTC. It fuzzes each token entry with four caller roles, compares sequences of 32 calls with a reference ledger and tests key registration, repeated initialization, a token returning `false` and a reentrant withdrawal. Halmos explores `stake`, `unstake` and `slashStake` for one request after setup, with full-width amounts and an arbitrary caller. It excludes the zero address, the contract and the proxy admin, which the proxy rejects.

The EVM checks use a fixed gateway, operator, token and proxy configuration. They rely on the execution tools, caller impersonation, solver and storage abstractions. No chain access is required. The scope excludes proxy upgrades, event correctness, gas exhaustion, arbitrary token implementations and other gateway operations.

## Reproduction

Use Linux x86-64, Python 3.12, curl, Lean 4.37.0 and [Forge 1.5.0](https://github.com/foundry-rs/foundry/commit/1c57854462289b2e71ee7654cd6666217ed86ffd) on `PATH`. From the repository root run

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
