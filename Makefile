.PHONY: check check-complete proof status negative check-ir

check: check-vm check-coverage proof check-bitvm check-fleet check-composition check-settlement check-contract-proofs
	python3 scripts/native.py
	python3 scripts/extract.py

check-complete:
	lake build +Claims.Recursion +Claims.Programs +Claims.Shard
	python3 scripts/complete.py

.PHONY: check-composition
check-composition:
	lake build +Claims.Composition
	lake env python3 Composition/check.py
	python3 Composition/Ziren/Normalize/check.py

.PHONY: check-settlement check-settlement-native
check-settlement:
	lake build +Claims.Settlement
	lake env python3 Composition/BitVM/check.py

check-settlement-native:
	lake build +Claims.Settlement
	lake env python3 Composition/BitVM/check.py --native

.PHONY: check-vm check-vm-addsub check-vm-cpu check-vm-memory check-vm-lookup
check-vm: check-vm-addsub check-vm-cpu check-vm-memory check-vm-lookup

check-vm-cpu:
	lake env python3 VM/Ziren/ZkmCoreMachine/CPU/check.py

check-vm-memory:
	lake env python3 VM/Ziren/ZkmCoreMachine/Memory/check.py

check-vm-lookup:
	lake env python3 VM/Ziren/ZkmCoreMachine/Lookup/check.py

check-vm-addsub:
	lake env python3 scripts/vm.py

proof:
	lake build
	python3 scripts/status.py

status:
	lake build
	python3 scripts/status.py --write

negative: proof
	python3 scripts/negative.py

check-ir:
	lake build +Claims.Recursion +Claims.Programs
	python3 scripts/check_ir.py

.PHONY: check-bitvm check-bitvm-graph check-bitvm-timelocks check-bitvm-rust check-bitvm-tla
check-bitvm: check-bitvm-graph check-bitvm-timelocks
	lake build +Claims.BitVM
	lake env python3 BitVM/negative.py

check-bitvm-graph:
	lake env python3 BitVM/Graph/check.py

check-bitvm-timelocks:
	lake env python3 BitVM/Timelocks/check.py

check-bitvm-rust:
	python3 BitVM/upstream.py rust

check-bitvm-tla:
	python3 BitVM/upstream.py tla

.PHONY: check-fleet check-fleet-native check-fleet-recovery
check-fleet: check-fleet-app
	lake build +Claims.Fleet +Claims.Placement
	lake env python3 Fleet/GPU/check.py
	lake env python3 Fleet/Leases/check.py
	lake env python3 Fleet/Quota/check.py
	lake env python3 Fleet/Policy/check.py

check-fleet-native: check-fleet-app-native
	python3 Fleet/upstream.py native

check-fleet-recovery:
	python3 Fleet/upstream.py recovery

.PHONY: check-fleet-app check-fleet-app-native check-contract-proofs check-contracts
check-fleet-app:
	lake env python3 Fleet/App/check.py

check-fleet-app-native:
	python3 Fleet/App/native.py

check-contract-proofs:
	lake env python3 Solidity/check.py --proof

check-contracts:
	lake env python3 Solidity/check.py

.PHONY: check-coverage check-vm-gate check-all
check-coverage:
	python3 tools/check_targets.py

check-vm-gate:
	python3 scripts/test_vm_gate.py

check-all: check negative check-complete check-ir check-vm-gate check-settlement-native \
           check-bitvm-rust check-bitvm-tla check-fleet-native check-fleet-recovery check-contracts
