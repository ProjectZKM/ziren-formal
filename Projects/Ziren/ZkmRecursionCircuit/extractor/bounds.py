"""Match the symbolic decomposition checks used for lookup slack and shard numbers."""
from sources import require


def decomposition(n):
    """Boolean checks, the top-seven guard at 31 bits and the weighted sum."""
    lines = [f"(b{i} * (b{i} - 1)) = 0" for i in range(n)]
    if n == 31:
        product = "(b30 * 1)"
        for i in range(29, 23, -1):
            product = f"({product} * b{i})"
        lines.extend(f"(b{i} * ({product} + 0)) = 0" for i in range(24))
    total = "((b0 * 1) + 0)"
    for i in range(1, n):
        total = f"({total} + (b{i} * {2**i}))"
    return lines + [f"{total} = x"]


def check_encoding(trace, observed):
    marker = "PASS extension limbs in observation and sampling order on both stages"
    require(observed.count(marker) == 1, "Missing extension limb check")
    expected = []
    for n in (0, 1, 22, 31):
        expected += [f"BITS {n}", *decomposition(31)]
    for n in (1, 22):
        expected += [f"WORK {n}", *decomposition(31), *(f"b{i} = 0" for i in range(n))]
    require(trace.splitlines() == expected * 2, "Unexpected sampled bit constraints")
    print("PASS canonical sampled bits and zero work bits in both recursion programs", flush=True)


def check_bounds(trace):
    lines = trace.splitlines()
    expected = []
    for n in (21, 31):
        expected.append(f"WIDTH {n}")
        expected.extend(decomposition(n))
        if n == 31:
            expected.extend(f"b{i} = 0" for i in range(16, 31))
    require(lines == expected, "Unrecognized bit decomposition trace")
    print("PASS 21-bit slack and 31-bit decomposition with 15 zero high bits", flush=True)


def check_heights(trace):
    expected = []
    for n in (1, 4, 16, 24):
        expected.append(f"CUBE {n}")
        expected.extend(f"(b{i} * (b{i} - 1)) = 0" for i in range(n + 1))
        total = "((b0 * 1) + 0)"
        low = "0"
        for i in range(n):
            low = f"(({low} + (b{i} * {2**i})) + 0)"
            total = f"({total} + (b{i+1} * {2**(i+1)}))"
        expected.append(f"{total} = x")
        expected.append(f"((((x - {low}) + 0) * {low}) + 0) = 0")
    for n in range(6):
        expected.append(f"PAD {n}")
        pairs = [(i, i+1) for i in range(n-1)]
        if n >= 3:
            pairs.append((0, n-1))
        for i, j in pairs:
            step = f"((x{i} - x{j}) + 0)"
            expected.append(f"(({step} * (({step} - 1) + 0)) + 0) = 0")
    require(trace.splitlines() == expected * 2, "Unexpected jagged row or padding guard")
    print("PASS jagged row heights and padding split in both recursion programs", flush=True)


def check_area(trace):
    expected = []
    for width in (6, 32):
        expected.append(f"WIDTH {width}")
        # Above 29 bits a row is zero above bit 30, and bits 30 and 29 are not both set.
        if width > 30:
            for k in range(8):
                expected += [f"b{k}_{i} = 0" for i in range(width - 31)]
                expected.append(f"(b{k}_{width - 31} * b{k}_{width - 30}) = 0")
        acc = "0"
        for i, x in enumerate("xxyuzvw"):
            expected.append(f"{acc} = p{i}")
            acc = f"(({acc} + {x}) + 0)"
            if i in (3, 6):
                expected.append(f"{acc} = {16 if i == 3 else 40}")
        final = "0"
        for i in range(width):
            final = f"(b7_{i} + (2 * {final}))"
        expected.append(f"{acc} = {final}")
    require(trace.splitlines() == expected * 2, "Unexpected jagged prefix or round-end scan")
    print("PASS jagged column prefixes, both round boundaries, final area and the bound on each start",
          flush=True)


def check_prefix(repo, trace):
    core = repo / "crates/recursion/core/src"
    chip = (core / "chips/prefix_sum_checks.rs").read_text()
    runtime = (core / "runtime/mod.rs").read_text()
    for marker in ["builder.assert_bool(local.x1);", "one - sum + prod.clone() + prod",
                   "local.felt_new_acc, local.x1 + two * local.felt_acc"]:
        require(marker in chip, f"Unexpected prefix chip equation {marker}")
    for marker in ["EF::ONE - x1_f - x2_ef + product + product", "x1_f + field_acc * F::TWO"]:
        require(marker in runtime, f"Unexpected prefix runtime equation {marker}")
    rows = trace.splitlines()
    require(len(rows) == 6, "Unexpected prefix probe count")
    for k, n in enumerate([2, 4, 10]):
        label, *bits = rows[2*k].split()
        require(label == "BITS" and len(set(bits)) == len(bits) == n, "Unexpected prefix inputs")
        scale, product = "1", "1"
        for i, bit in enumerate(bits):
            den = f"(((p{i}+p{i})-1)+0)"
            ratio = f"((((1-p{i})+0)/{den})+0)"
            term = f"({ratio}+{bit})"
            product = f"({product}*{term})" if i else f"({term}*1)"
            scale = f"(({scale}*{den})+0)"
        require(rows[2*k+1] == f"({product}*{scale})=y", "Unexpected Shrink scale or ratio")
    print("PASS prefix chip equations, Shrink ratios and shared scale", flush=True)
