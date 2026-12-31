.PHONY: check check-complete proof status negative check-ir

check: proof
	python3 scripts/native.py
	python3 scripts/extract.py

check-complete:
	lake build +Claims.Recursion +Claims.Programs +Claims.Shard
	python3 scripts/complete.py

.PHONY: check-vm
check-vm:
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
