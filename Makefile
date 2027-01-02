.PHONY: check check-complete proof status negative check-ir

.PHONY: build
# Parallel targets each call `lake build`. Two cold builds of one module collide on its
# object files, so one complete build runs first and the later calls only read.
build:
	python3 tools/deps.py --check
	lake build

check: check-vm check-imports check-coverage proof check-bitcoin check-bitvm check-fleet check-composition check-settlement check-contract-proofs
	python3 tools/native.py
	python3 tools/extract.py

check-complete: build
	python3 Projects/Ziren/ZkmRecursionCircuit/extractor/test_recursion_models.py
	lake build +Claims.Recursion +Claims.Programs +Claims.Shard
	python3 Projects/Ziren/ZkmRecursionCircuit/extractor/complete.py

.PHONY: check-hyperliquid-funding
check: check-hyperliquid-funding
ifneq ($(MAKECMDGOALS),check-hyperliquid-funding)
check-hyperliquid-funding: build
endif
check-hyperliquid-funding:
	lake build +Claims.HyperliquidFunding +Projects.Hyperliquid.Funding.Examples
	lake env python3 Projects/Hyperliquid/Funding/check.py

.PHONY: check-margin-semantics check-liquidation-semantics btc-rules-model
btc-rules-model:
	lake build +Projects.Hyperliquid.Rules.Model

check-margin-semantics check-liquidation-semantics: btc-rules-model
	lake env $(SOLVER_PYTHON) Projects/Hyperliquid/Rules/verify.py $(patsubst check-%-semantics,%,$@)

.PHONY: check-funding-semantics
check-funding-semantics:
	lake build +Projects.Hyperliquid.Semantics.Model
	lake env $(SOLVER_PYTHON) Projects/Hyperliquid/Semantics/verify.py

.PHONY: check-simulation-core
check: check-simulation-core
check-simulation-core: build
	lake build +Lib.Simulation
	lake env python3 tools/simulation_audit.py

.PHONY: check-bridge-core
check: check-bridge-core
check-bridge-core: build
	lake build +Lib.Bridge
	lake env python3 tools/bridge_audit.py

.PHONY: check-bridge-progress
check: check-bridge-progress
ifneq ($(MAKECMDGOALS),check-bridge-progress)
check-bridge-progress: build
endif
check-bridge-progress:
	lake build +Claims.BridgeProgress +Composition.Metis.ERC20.Examples +Composition.BitVM.Execution.Fixture
	lake env python3 tools/bridge_progress_audit.py

.PHONY: check-conformance-core check-conformance-history
check: check-conformance-core
check-conformance-core: build
	lake build +Lib.Conformance +Composition.Metis.ERC20.Conformance
	lake env python3 tools/conformance_audit.py

HISTORY ?= .work/bitvm-foundry.json
check-conformance-history:
	lake build +Lib.Conformance +Composition.BitVM.History.Profile
	lake env lean -DwarningAsError=true tests/ObservedHistory.lean
	lake env python3 Composition/BitVM/History/conformance.py "$(HISTORY)"

.PHONY: check-hyperliquid-liquidation
check: check-hyperliquid-liquidation
ifneq ($(filter check check-all,$(MAKECMDGOALS)),)
check-hyperliquid-liquidation: build
endif
check-hyperliquid-liquidation:
	lake build +Claims.HyperliquidLiquidation +Projects.Hyperliquid.Liquidation.Boundary
	lake env python3 Projects/Hyperliquid/Liquidation/check.py

.PHONY: check-composition
check-composition: build
	lake build +Claims.Composition
	lake env python3 Composition/check.py
	python3 Composition/Ziren/Normalize/check.py

.PHONY: check-settlement check-settlement-native
check-settlement: build
	lake build +Claims.Settlement +Claims.HappySettlement +Claims.DisproveSettlement +Claims.Gateway
	lake env python3 Composition/BitVM/check.py
	lake env python3 Composition/BitVM/Regions/check.py
	lake env python3 Composition/BitVM/Scenarios/check.py
	lake env python3 Composition/BitVM/Happy/negative.py
	lake env python3 Composition/BitVM/Machine/negative.py
	lake env python3 Composition/BitVM/SemanticDiff/check.py

check-settlement-native: build
	lake build +Claims.Settlement +Claims.HappySettlement +Claims.DisproveSettlement +Claims.Gateway
	lake env python3 Composition/BitVM/check.py --native

.PHONY: check-vm check-vm-addsub check-vm-alu check-vm-cpu check-vm-memory check-vm-lookup check-vm-zirendet check-vm-integer
check-vm: check-vm-addsub check-vm-alu check-vm-integer check-vm-step check-vm-syscall check-vm-receivers check-vm-cpu check-vm-memory check-vm-lookup check-vm-legacy check-vm-zirendet check-vm-forms check-vm-isa check-vm-decode

# The vendored ZirenDet sources still equal their manifest and the pinned Ziren tree.
check-vm-zirendet:
	python3 Projects/Ziren/ZkmCoreMachine/ZirenDet/test_check.py
	python3 Projects/Ziren/ZkmCoreMachine/ZirenDet/check.py

# A test: the pinned ISA vectors and decoder dump, evaluated by the kernel on the vendored model.
# The native step decodes the vector words again with the pinned executor.
.PHONY: check-vm-isa
check-vm-isa: build
	python3 Projects/Ziren/ZkmCoreMachine/Isa/test_check.py
	lake env python3 Projects/Ziren/ZkmCoreMachine/Isa/check.py
	python3 Projects/Ziren/ZkmCoreMachine/Isa/native.py

# The executor decoder, extracted with Hax, against the ISA model on every word, and the
# Program table. The negative controls recompile the proofs. The native test runs the pinned
# executor. The last target reruns Hax.
.PHONY: check-vm-decode check-vm-decode-negative check-vm-decode-native check-vm-decode-hax
check-all: check-vm-decode-negative check-vm-decode-native check-vm-decode-hax
check-vm-decode: build
	lake build +Claims.Decode
	lake env python3 Projects/Ziren/ZkmCoreMachine/Decode/check.py

check-vm-decode-negative: build
	lake build +Claims.Decode
	lake env python3 Projects/Ziren/ZkmCoreMachine/Decode/negative.py

check-vm-decode-native: build
	lake build +Claims.Decode
	lake env python3 Projects/Ziren/ZkmCoreMachine/Decode/native.py

check-vm-decode-hax:
	python3 Projects/Ziren/ZkmCoreMachine/Decode/upstream.py

.PHONY: check-vm-forms check-vm-forms-all
check-all: check-vm-forms-all
check-vm-forms:
	lake env python3 Projects/Ziren/ZkmCoreMachine/Forms/check.py

check-vm-forms-all:
	lake env python3 Projects/Ziren/ZkmCoreMachine/Forms/check.py --all --pristine

check-vm-cpu:
	lake env python3 Projects/Ziren/ZkmCoreMachine/CPU/check.py

check-vm-memory: build
	python3 Projects/Ziren/ZkmCoreMachine/Memory/test_reviewed.py
	lake env python3 Projects/Ziren/ZkmCoreMachine/Memory/check.py

check-vm-lookup: build
	lake env python3 Projects/Ziren/ZkmCoreMachine/Lookup/check.py

check-vm-addsub:
	lake env python3 Projects/Ziren/ZkmCoreMachine/AddSub/check.py

.PHONY: check-vm-alu-negative
check-all: check-vm-alu-negative
check-vm-alu:
	lake env python3 Projects/Ziren/ZkmCoreMachine/Alu/check.py

check-vm-alu-negative:
	lake env python3 Projects/Ziren/ZkmCoreMachine/Alu/negative.py

.PHONY: check-vm-rows
check-all: check-vm-rows
check-vm-rows: build
	lake env python3 Projects/Ziren/ZkmCoreMachine/Trace/native.py

.PHONY: check-vm-integer-negative
check-all: check-vm-integer-negative
check-vm-integer: build
	lake env python3 Projects/Ziren/ZkmCoreMachine/Integer/check.py

check-vm-integer-negative: build
	lake env python3 Projects/Ziren/ZkmCoreMachine/Integer/negative.py

.PHONY: check-vm-step check-vm-step-negative
check-all: check-vm-step-negative
check-vm-step: build
	lake env python3 Projects/Ziren/ZkmCoreMachine/Step/check.py

check-vm-step-negative: build
	lake env python3 Projects/Ziren/ZkmCoreMachine/Step/negative.py

.PHONY: check-vm-syscall check-vm-syscall-negative
check-all: check-vm-syscall-negative
check-vm-syscall: build
	lake env python3 Projects/Ziren/ZkmCoreMachine/Syscall/check.py

check-vm-syscall-negative: build
	lake env python3 Projects/Ziren/ZkmCoreMachine/Syscall/negative.py

.PHONY: check-vm-precompile check-vm-precompile-fields check-vm-precompile-curves
.PHONY: check-vm-precompile-tower check-vm-precompile-shifts check-vm-precompile-negative
check-vm: check-vm-precompile
check-all: check-vm-precompile-fields check-vm-precompile-curves check-vm-precompile-tower
check-all: check-vm-precompile-shifts check-vm-precompile-negative
check-vm-precompile: build
	lake env python3 Projects/Ziren/ZkmCoreMachine/Precompile/check.py

check-vm-precompile-fields: build
	lake env python3 Projects/Ziren/ZkmCoreMachine/Precompile/check.py --fields

check-vm-precompile-curves: build
	lake env python3 Projects/Ziren/ZkmCoreMachine/Precompile/check.py --curves

check-vm-precompile-tower: build
	lake env python3 Projects/Ziren/ZkmCoreMachine/Precompile/check.py --tower

check-vm-precompile-shifts: build
	lake env python3 Projects/Ziren/ZkmCoreMachine/Precompile/check.py --shifts

check-vm-precompile-negative: build
	lake env python3 Projects/Ziren/ZkmCoreMachine/Precompile/negative.py
	lake env python3 Projects/Ziren/ZkmCoreMachine/Precompile/negative.py --fields
	lake env python3 Projects/Ziren/ZkmCoreMachine/Precompile/negative.py --curves
	lake env python3 Projects/Ziren/ZkmCoreMachine/Precompile/negative.py --tower
	lake env python3 Projects/Ziren/ZkmCoreMachine/Precompile/negative.py --shifts

.PHONY: check-vm-receivers check-vm-receivers-negative
check-all: check-vm-receivers-negative
check-vm-receivers: build
	lake env python3 Projects/Ziren/ZkmCoreMachine/Receivers/check.py

check-vm-receivers-negative: build
	lake env python3 Projects/Ziren/ZkmCoreMachine/Receivers/negative.py

# Fetch the pinned dependencies, apply the recorded Lean v4.37.0 patches and get Mathlib's cache.
.PHONY: deps
deps:
	lake resolve-deps
	python3 tools/deps.py
	lake exe cache get

proof: build
	lake build
	python3 tools/status.py

status: build
	lake build
	python3 tools/status.py --write

negative: proof
	python3 tools/negative.py

check-ir: build
	lake build +Claims.Recursion +Claims.Programs
	python3 Projects/Ziren/ZkmRecursionCircuit/extractor/check_ir.py

.PHONY: check-bitvm check-bitvm-take1 check-bitvm-graph check-bitvm-timelocks check-bitvm-rust check-bitvm-tla
check-bitvm: build check-bitvm-graph check-bitvm-timelocks check-bitvm-take1
	python3 Composition/BitVM/Mainnet/test_templates.py
	lake build +Claims.BitVM +Claims.Take1
	lake env python3 Projects/BitVMNode/BitvmGc/negative.py

check-bitvm-graph:
	lake env python3 Projects/BitVMNode/BitvmGc/Graph/check.py

check-bitvm-take1: build
	lake env python3 Projects/BitVMNode/BitvmGc/Take1/check.py

check-bitvm-timelocks:
	lake env python3 Projects/BitVMNode/BitvmGc/Timelocks/check.py

check-bitvm-rust:
	python3 Projects/BitVMNode/BitvmGc/upstream.py rust

check-bitvm-tla:
	python3 Projects/BitVMNode/BitvmGc/upstream.py tla

.PHONY: check-bitcoin
check-bitcoin: build
	lake build +Claims.Tape
	lake env python3 Projects/BitcoinStarkVerifier/WhirGc/check.py

.PHONY: check-fleet check-fleet-native check-fleet-recovery
check-fleet: build check-fleet-app
	lake build +Claims.Fleet +Claims.Placement
	lake env python3 Projects/ZkmFleet/GPU/check.py
	lake env python3 Projects/ZkmFleet/Leases/check.py
	lake env python3 Projects/ZkmFleet/Quota/check.py
	lake env python3 Projects/ZkmFleet/Policy/check.py

check-fleet-native: check-fleet-app-native
	python3 Projects/ZkmFleet/upstream.py native

check-fleet-recovery:
	python3 Projects/ZkmFleet/upstream.py recovery

.PHONY: check-fleet-app check-fleet-app-native check-contract-proofs check-contracts
check-fleet-app:
	lake env python3 Projects/ZkmFleet/App/check.py

check-fleet-app-native:
	python3 Projects/ZkmFleet/App/native.py

check-contract-proofs:
	lake env python3 Projects/BitVML2Contracts/check.py --proof

.PHONY: check-metis-mainnet
check: check-metis-mainnet
ifneq ($(filter check check-all,$(MAKECMDGOALS)),)
check-metis-mainnet: build
endif
check-metis-mainnet:
	lake build +Composition.Metis.Mainnet.Legacy
	lake env python3 Composition/Metis/Mainnet/check.py
	lake build +Composition.Metis.Mainnet.History.Balance
	lake env python3 Composition/Metis/Mainnet/History/verify.py

.PHONY: check-metis-erc20
check-all: check-metis-erc20
check-metis-erc20:
	lake build +Claims.MetisERC20
	lake env python3 Composition/Metis/ERC20/verify.py

.PHONY: check-metis-principal check-metis-principal-native
check: check-metis-principal
check-all: check-metis-principal-native
ifneq ($(filter check check-all,$(MAKECMDGOALS)),)
check-metis-principal: build
endif
check-metis-principal:
	lake build +Claims.MetisPrincipal +Composition.Metis.Principal.Tests
	lake env python3 Composition/Metis/Principal/check.py

check-metis-principal-native: check-metis-principal
	lake env python3 Composition/Metis/Principal/native.py

.PHONY: check-bridge-query-kernel
check-bridge-query-kernel: check-transition-semantics
	lake env python3 tools/transitions/kernel/test_verify.py
	lake env python3 tools/transitions/kernel/verify.py

.PHONY: check-transition-binding check-transition-semantics
check: check-transition-binding
ifneq ($(filter-out check-transition-binding check-transition-semantics check-bridge-query-kernel,$(MAKECMDGOALS)),)
check-transition-binding check-transition-semantics: build
endif
check-transition-binding:
	lake build +Lib.TransitionSMT
	lake env python3 tools/transitions/semantics.py --lean-only
check-transition-semantics:
	lake build +Lib.TransitionSMT
	lake env $(SOLVER_PYTHON) tools/transitions/semantics.py

.PHONY: check-metis-transitions check-metis-transitions-native
check: check-metis-transitions
check-all: check-metis-transitions-native
ifneq ($(filter check check-all,$(MAKECMDGOALS)),)
check-metis-transitions: build
endif
check-metis-transitions:
	lake build +Composition.Metis.Settlement.Model
	lake env python3 Composition/Metis/Transitions/adapter.py export .work/transition-metis/rules.json
	cmp Composition/Metis/Transitions/rules.json .work/transition-metis/rules.json
	lake env python3 Composition/Metis/Transitions/test_adapter.py

check-metis-transitions-native: check-metis-transitions
	lake env python3 tools/transitions/run.py .work/transition-metis --adapter Composition/Metis/Transitions/adapter.py --native

.PHONY: check-metis-settlement check-metis-settlement-native
check: check-metis-settlement
check-all: check-metis-settlement-native
ifneq ($(filter check check-all,$(MAKECMDGOALS)),)
check-metis-settlement: build
endif
check-metis-settlement:
	lake build +Composition.Metis.Settlement.Proofs
	lake env python3 Composition/Metis/Settlement/verify.py
	python3 Composition/Metis/Settlement/test_verify.py

check-metis-settlement-native: check-metis-settlement
	lake env python3 Composition/Metis/Settlement/verify.py --native

check-contracts:
	lake env python3 Projects/BitVML2Contracts/check.py

.PHONY: dashboard check-dashboard
ifeq ($(strip $(REPORT)),)
dashboard: reports
endif
dashboard:
	python3 tools/dashboard/build.py --report "$(if $(REPORT),$(REPORT),.work/report.json)"

check-dashboard:
	python3 tools/dashboard/test_build.py

.PHONY: check-coverage check-vm-gate check-all
# The offline inventory remains independent of the proof-only Lake build.
.PHONY: check-generated
check-generated:
	python3 tools/generated/manifest.py
	python3 tools/generated/test_manifest.py
	python3 tools/generated/changes.py
	python3 tools/generated/test_changes.py

.PHONY: check-generated-rebuild
check-generated: test-generated-rebuild
.PHONY: test-generated-rebuild
test-generated-rebuild:
	python3 tools/generated/test_rebuild.py

check-generated-rebuild: check-generated
	python3 tools/generated/rebuild.py

check-coverage: check-dashboard check-generated
	python3 tools/check_targets.py
	python3 tools/test_sources.py
	python3 Projects/BitcoinStarkVerifier/WhirGc/extractor/test_tape_models.py

check-vm-gate:
	python3 Projects/Ziren/ZkmCoreMachine/test_vm_gate.py

check-all: check-vm-determinism check negative check-complete check-ir check-vm-gate check-settlement-native \
           check-bitvm-rust check-bitvm-tla check-fleet-native check-fleet-recovery check-contracts

.PHONY: check-imports
check-imports:
	lake env python3 tools/check_imports.py --strict-lib
	lake env python3 tools/test_check_imports.py

.PHONY: check-vm-selectors check-vm-selector-retry
check-all: check-vm-selectors
check-vm-selectors:
	python3 Projects/Ziren/ZkmCoreMachine/Legacy/Batch/transfer_test.py
	lake env python3 Projects/Ziren/ZkmCoreMachine/Legacy/Batch/transfer.py

check-vm-selector-retry: check-vm-selectors

.PHONY: check-vm-legacy check-vm-legacy-full
check-all check-vm-legacy-full: LEGACY_ARGS := --full
check-vm-legacy-full: check-vm-legacy
check-vm-legacy:
	python3 Projects/Ziren/ZkmCoreMachine/Legacy/check.py $(LEGACY_ARGS)
	lake env python3 Projects/Ziren/ZkmCoreMachine/Legacy/Reuse/check.py

LEGACY_BATCH := Projects/Ziren/ZkmCoreMachine/Legacy/Batch
DETERMINISM_WORKERS ?= 4
DETERMINISM_TIMEOUT ?= 7200
DETERMINISM_AFFINITY = $(if $(DETERMINISM_CPUS),--cpus $(DETERMINISM_CPUS))
DETERMINISM_LIMITS = $(if $(DETERMINISM_SLOTS),--worker-limit-file $(DETERMINISM_SLOTS)) $(if $(DETERMINISM_RESERVE_GIB),--reserve-gib $(DETERMINISM_RESERVE_GIB))
DETERMINISM_ARGS = --workers $(DETERMINISM_WORKERS) $(DETERMINISM_AFFINITY)
DETERMINISM_RUN := .work/current-dets/verified.path

.PHONY: check-vm-determinism
check-vm-determinism:
	python3 $(LEGACY_BATCH)/current_test.py
	lake env python3 $(LEGACY_BATCH)/replay_test.py
	lake env python3 $(LEGACY_BATCH)/library/proof_only.py --check
	lake env python3 $(LEGACY_BATCH)/current.py $(DETERMINISM_ARGS) --timeout $(DETERMINISM_TIMEOUT) $(DETERMINISM_LIMITS) --run-file $(DETERMINISM_RUN)
	python3 $(LEGACY_BATCH)/split_test.py "$$(cat $(DETERMINISM_RUN))"
	lake env python3 $(LEGACY_BATCH)/replay.py "$$(cat $(DETERMINISM_RUN))" $(DETERMINISM_ARGS)

.PHONY: check-arklib
check: check-arklib
check-arklib:
	python3 tools/arklib_bridge.py

.PHONY: check-recursion-machine check-recursion-machine-negative
check: check-recursion-machine
check-recursion-machine: build
	lake build +Claims.Machine +Claims.Lowering
	python3 Projects/Ziren/ZkmRecursionCore/check.py

check-all: check-recursion-machine-negative
check-recursion-machine-negative:
	python3 Projects/Ziren/ZkmRecursionCore/negative.py

# Regenerates the constraint folding of the core and wrap machines and proves it chip by chip. The
# second target adds the 23 large chips and takes about 50 minutes of processor time.
.PHONY: check-folders check-folders-all
check: check-folders
check-folders: build
	lake build +Claims.Conformance
	lake env python3 Projects/Ziren/ZkmRecursionCore/folders.py

# Derives the Picus relations of the row theorems from the exported constraints and lookups of the
# core chips. The first target covers the instruction, system call and memory chips, the second
# one all chips with constraints.
.PHONY: check-vm-agreement check-vm-agreement-all check-vm-agreement-negative
AGREEMENT_WORKERS ?= 4
check: check-vm-agreement
check-vm-agreement: build
	lake build +Claims.Agreement
	lake env python3 Projects/Ziren/ZkmCoreMachine/Agreement/check.py --workers $(AGREEMENT_WORKERS)

check-all: check-vm-agreement-all check-vm-agreement-negative
check-vm-agreement-all: build
	lake build +Claims.Agreement
	lake env python3 Projects/Ziren/ZkmCoreMachine/Agreement/check.py --all --workers $(AGREEMENT_WORKERS)

check-vm-agreement-negative: build
	lake env python3 Projects/Ziren/ZkmCoreMachine/Agreement/negative.py

FOLDER_WORKERS ?= 4
check-all: check-folders-all
check-folders-all: build
	lake build +Claims.Conformance
	lake env python3 Projects/Ziren/ZkmRecursionCore/folders.py --all --workers $(FOLDER_WORKERS)

# Extracts recursion programs and proves in the kernel that they assert the equations of the native
# shard verifier. The second target adds the large programs. The third one builds the probe eleven times.
.PHONY: check-recursion-equations check-recursion-equations-all check-recursion-equations-negative
check: check-recursion-equations
check-recursion-equations: build
	lake build +Claims.Equations
	python3 Projects/Ziren/ZkmRecursionCore/equations.py

EQUATION_WORKERS ?= 2
check-all: check-recursion-equations-all check-recursion-equations-negative
check-recursion-equations-all: build
	lake build +Claims.Equations
	python3 Projects/Ziren/ZkmRecursionCore/equations.py --all --workers $(EQUATION_WORKERS)
check-recursion-equations-negative: build
	python3 Projects/Ziren/ZkmRecursionCore/equations_negative.py

# A test that the recursion programs cover the chips of the native machine.
.PHONY: check-chip-sets
check-all: check-chip-sets
check-chip-sets:
	python3 Projects/Ziren/ZkmRecursionCore/chipsets.py

.PHONY: check-poseidon2-precompile check-poseidon2-precompile-negative
check: check-poseidon2-precompile
check-poseidon2-precompile: build
	lake build +Claims.Poseidon2
	python3 Projects/Ziren/ZkmCoreMachine/Poseidon2/check.py

check-all: check-poseidon2-precompile-negative
check-poseidon2-precompile-negative: build
	python3 Projects/Ziren/ZkmCoreMachine/Poseidon2/negative.py

.PHONY: check-shard-level
check: check-shard-level
check-shard-level: build
	lake build +Claims.ShardLevel
	lake env python3 Composition/Ziren/Soundness/negative.py

.PHONY: check-hash-precompiles check-hash-precompiles-sample check-hash-precompiles-negative
check: check-hash-precompiles
check-hash-precompiles: build
	python3 Projects/Ziren/ZkmCoreMachine/Hash/test_sample_cache.py
	lake build +Claims.Hash
	python3 Projects/Ziren/ZkmCoreMachine/Hash/check.py

check-all: check-hash-precompiles-sample check-hash-precompiles-negative
# The kernel evaluates the premises of the call theorems on a generated trace.
ifneq ($(filter check-all check-hash-precompiles,$(MAKECMDGOALS)),)
check-hash-precompiles-sample: check-hash-precompiles
endif
check-hash-precompiles-sample: build
	python3 Projects/Ziren/ZkmCoreMachine/Hash/check.py --restore-sample
	lake build +Projects.Ziren.ZkmCoreMachine.HashSample.Premises
check-hash-precompiles-negative: build
	python3 Projects/Ziren/ZkmCoreMachine/Hash/negative.py

.PHONY: check-balance
check: check-balance
check-balance: build
	lake build +Claims.Balance +Claims.Machine +Claims.Lowering
	lake env python3 Projects/Ziren/ZkmRecursionCore/balance.py

.PHONY: check-core-balance
check: check-core-balance
check-core-balance: build
	lake build +Claims.Balance +Claims.CoreBalance
	python3 Projects/Ziren/ZkmCoreMachine/Balance/check.py
	lake env python3 Projects/Ziren/ZkmCoreMachine/Balance/negative.py

.PHONY: check-circuits check-circuits-hax
check: check-circuits
check-circuits: build
	lake build +Claims.Circuits
	lake env python3 Projects/BitVMNode/Circuits/check.py

# The scripts that carry the operator's public values, the Gateway's inclusion check and
# input parser, and the link between the operator proof and the settlement claims.
.PHONY: check-goat-mainnet
check: check-goat-mainnet
check-goat-mainnet:
	lake build +Composition.GOATNative.Receipt
	lake env python3 Composition/GOATNative/check.py
	python3 Composition/GOATNative/Mainnet/review.py
	python3 Composition/GOATNative/Mainnet/test_mainnet.py

.PHONY: check-operator-settlement
check: check-operator-settlement
check-operator-settlement: build
	lake build +Claims.OperatorSettlement +Claims.GatewaySpv
	lake env python3 Projects/BitVMNode/Assert/check.py
	lake env python3 Projects/BitVML2Contracts/Spv/check.py

.PHONY: check-goat-transitions check-goat-transitions-native
check: check-goat-transitions
check-all: check-goat-transitions-native
ifneq ($(filter-out check-goat-transitions check-goat-transitions-native,$(MAKECMDGOALS)),)
check-goat-transitions: build
endif
check-goat-transitions:
	lake build +Composition.BitVM.Settlement.Schedules
	mkdir -p .work/transition-goat
	lake env python3 Composition/BitVM/Transitions/adapter.py export .work/transition-goat/rules.json
	cmp Composition/BitVM/Transitions/rules.json .work/transition-goat/rules.json
	lake env python3 Composition/BitVM/Transitions/tests.py
check-goat-transitions-native: check-goat-transitions
	lake env python3 tools/transitions/run.py .work/transition-goat --adapter Composition/BitVM/Transitions/adapter.py --native

.PHONY: check-goat-settlement
check: check-goat-settlement
# Join the shared build barrier during parallel suites. A standalone invocation
# only needs the simulation, execution model and settlement lemmas.
ifneq ($(MAKECMDGOALS),check-goat-settlement)
check-goat-settlement: build
endif
check-goat-settlement:
	lake build +Composition.BitVM.Settlement.Schedules +Composition.BitVM.History.Profile
	lake env python3 Composition/BitVM/Settlement/check.py $(if $(VERIFICATION_REVISION),--revision "$(VERIFICATION_REVISION)")

.PHONY: check-goat-principal
check: check-goat-principal
ifneq ($(MAKECMDGOALS),check-goat-principal)
check-goat-principal: build
endif
check-goat-principal:
	lake build +Claims.GoatPrincipal +Composition.BitVM.Execution.Generate +Lib.Simulation
	lake env python3 Composition/BitVM/Principal/check.py

.PHONY: check-metis-bridge
check: check-metis-bridge
check-metis-bridge: build
	lake build +Claims.MetisBridge
	lake env python3 Composition/Metis/check.py

.PHONY: check-zkm-contracts check-zkm-contracts-native
check: check-zkm-contracts
check-zkm-contracts: build
	lake build +Claims.MetisVerifier
	lake env python3 Projects/ZkmContracts/check.py

check-all: check-zkm-contracts-native
check-zkm-contracts-native:
	python3 Projects/ZkmContracts/native.py

check-all: check-circuits-hax
check-circuits-hax:
	python3 Projects/BitVMNode/Circuits/upstream.py

.PHONY: check-wrap-outer check-wrap-outer-negative
check: check-wrap-outer
check-wrap-outer: build
	lake build +Claims.WrapOuter +Claims.OuterCircuit
	python3 Projects/Ziren/ZkmRecursionGnark/check.py

check-all: check-wrap-outer-negative
check-wrap-outer-negative:
	python3 Projects/Ziren/ZkmRecursionGnark/negative.py

# Builds the whole outer circuit on a dummy proof. Takes about five minutes.
.PHONY: check-outer-circuit check-outer-circuit-negative
check: check-outer-circuit
check-outer-circuit: build
	lake build +Claims.OuterCircuit
	python3 Projects/Ziren/ZkmRecursionGnark/circuit.py

check-all: check-outer-circuit-negative
check-outer-circuit-negative: build
	lake build +Claims.OuterCircuit
	python3 Projects/Ziren/ZkmRecursionGnark/circuit_negative.py

# Extracts the whole Shrink and Compose programs from the pinned source and
# replays them through the compiler model. Takes about twenty minutes and 7 GB.
.PHONY: check-recursion-programs
check-all: check-recursion-programs
check-recursion-programs: build
	lake build +Claims.Lowering
	python3 Projects/Ziren/ZkmRecursionCore/programs.py

SECOND_WORKERS ?= 3
SECOND_RUN := .work/second-dets/verified.path

.PHONY: check-vm-second
check-all: check-vm-second
check-vm-second: build
	python3 $(LEGACY_BATCH)/second_test.py
	lake env python3 $(LEGACY_BATCH)/second.py --workers $(SECOND_WORKERS) --run-file $(SECOND_RUN)
	lake env python3 $(LEGACY_BATCH)/second_controls.py "$$(cat $(SECOND_RUN))"

.PHONY: check-vm-tables
check-all: check-vm-tables
check-vm-tables: build
	python3 $(LEGACY_BATCH)/second_test.py
	lake env python3 $(LEGACY_BATCH)/tables.py --workers $(SECOND_WORKERS)

.PHONY: check-gateway-regions
check-gateway-regions:
	lake build +Composition.BitVM.Regions.Samples
	lake env python3 Composition/BitVM/Regions/check.py

.PHONY: check-gateway-scenarios
check-gateway-scenarios: check-gateway-regions
	lake build +Composition.BitVM.Scenarios.Policy
	lake env python3 Composition/BitVM/Scenarios/check.py

SOLVER_PYTHON ?= python3
.PHONY: check-symbolic check-symbolic-native
check-symbolic check-symbolic-native:
	$(SOLVER_PYTHON) tools/solvers/test_runner.py
	$(SOLVER_PYTHON) tools/solvers/test_bounded.py
	lake build +Composition.Metis.Settlement.Model +Composition.BitVM.Settlement.Schedules
	$(SOLVER_PYTHON) tools/solvers/run.py --bounded $(if $(filter check-symbolic-native,$@),--native)
	$(SOLVER_PYTHON) tools/solvers/test_bridges.py

.PHONY: check-bridge-solvers
check-bridge-solvers:
	$(SOLVER_PYTHON) tools/solvers/run.py --bridges
	$(SOLVER_PYTHON) tools/solvers/test_bridges.py

.PHONY: check-solvers
check-solvers:
	$(SOLVER_PYTHON) tools/solvers/test_runner.py
	$(SOLVER_PYTHON) tools/solvers/run.py

.PHONY: check-smt-codec
check: check-smt-codec
check-smt-codec:
	lake build +Lib.SmtEval
	lake env python3 tools/solvers/kernel/codec.py
	python3 tools/solvers/kernel/test_kernel.py

.PHONY: check-query-kernel check-query-witnesses
check: check-query-kernel
check-query-kernel:
	python3 tools/solvers/kernel/test_kernel.py
	lake env python3 tools/solvers/kernel/audit.py

check-query-witnesses: check-bridge-solvers
	lake env python3 tools/solvers/kernel/audit.py --evidence .work/solvers/linear.json

.PHONY: check-reports
check-dashboard: check-reports
check-reports:
	python3 tools/reports/test_properties.py
	python3 tools/reports/test_evidence.py
	python3 tools/reports/test_zf.py
	python3 tools/reports/test_paths.py
	python3 tools/reports/test_impact.py
	python3 tools/reports/test_plan.py
	python3 tools/reports/test_local_symbols.py
	python3 tools/reports/test_upstream.py
	python3 tools/reports/test_units.py
	python3 tools/reports/test_generated_inputs.py
	python3 tools/test_mutation_properties.py
	python3 tools/reports/test_contract.py
	python3 tools/reports/test_channels.py
	python3 tools/reports/test_export.py
	python3 tools/reports/test_settlement.py
	python3 Composition/BitVM/Reports/test_export.py

.PHONY: reports
reports:
	python3 tools/reports/export.py --save-reports .work/reports

.PHONY: check-hyperliquid-validator-history
check: check-hyperliquid-validator-history
check-hyperliquid-validator-history:
	lake build +Composition.Hyperliquid.ValidatorHistory.Bounds
	lake env python3 Composition/Hyperliquid/ValidatorHistory/check.py
	python3 Composition/Hyperliquid/ValidatorHistory/test_oracle.py

.PHONY: check-hyperliquid-margin
check: check-hyperliquid-margin
ifneq ($(MAKECMDGOALS),check-hyperliquid-margin)
check-hyperliquid-margin: build
endif
check-hyperliquid-margin:
	lake build +Claims.HyperliquidMargin
	lake env python3 Projects/Hyperliquid/Margin/check.py

.PHONY: check-hyperliquid-replay
check: check-hyperliquid-replay
check-hyperliquid-replay:
	lake build +Claims.HyperliquidReplay
	lake env python3 Composition/Hyperliquid/check.py
	python3 Composition/Hyperliquid/Oracle/check.py
	python3 Composition/Hyperliquid/Settlement/replay.py --json
	python3 Composition/Hyperliquid/Settlement/test_replay.py

.PHONY: check-transition-generator
check: check-transition-generator
check-transition-generator:
	python3 tools/transitions/test_generate.py

.PHONY: check-generated-certificates
check-generated-certificates:
	$(SOLVER_PYTHON) tools/certificates/generated.py $(GENERATED_CERTIFICATE_FLAGS)

.PHONY: check-smt-certificates
check-smt-certificates:
	$(SOLVER_PYTHON) tools/certificates/accept.py

.PHONY: check-generated-evidence verify-generated-evidence
check-generated-evidence:
	python3 tools/solvers/kernel/generated.py --start
	$(MAKE) verify-generated-evidence || { rc=$$?; python3 tools/solvers/kernel/generated.py --failed; exit $$rc; }

verify-generated-evidence:
	$(MAKE) check-bridge-query-kernel
	$(MAKE) check-funding-semantics
	$(MAKE) check-margin-semantics check-liquidation-semantics
	$(MAKE) check-generated-certificates GENERATED_CERTIFICATE_FLAGS="--require-all $(CERTIFICATE_FLAGS)"
	lake build +Lib.SmtEval +Projects.Hyperliquid.Rules.Meaning +Projects.Hyperliquid.Semantics.Emit
	python3 tools/reports/claim_evidence.py
	lake env python3 tools/solvers/kernel/generated.py

.PHONY: check-lean-dependencies
check-lean-dependencies:
	python3 tools/reports/test_lean_dependencies.py
	python3 tools/reports/claim_evidence.py
	lake env python3 -m tools.reports.lean_dependencies
