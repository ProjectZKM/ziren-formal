"""Recognize the extension-field expressions and challenge order of partial sumcheck."""
from sources import ROOT, require


def trace(widths, order):
    events = []
    previous = None
    for i, width in enumerate(widths):
        cs = [f"c{i}_{j}" for j in range(width)]
        total = f"({cs[0]}+0)"
        skip = not i and order == "skip"
        for c in (cs[16::16] if skip else cs[1:]):
            total = f"({total}+{c})"
        current = f"({total}*16)" if skip else f"({cs[0]}+{total})"
        events.append(f"{previous}={current}" if i else f"{current}=sum")
        events.extend(f"observe {c}" for c in cs)
        previous = f"(a{i}*0)"
        for j, c in enumerate(reversed(cs)):
            if j:
                previous = f"({previous}*a{i})"
            previous = f"({previous}+{c})"
    coords = list(range(len(widths)))
    if order != "sample":
        coords.reverse()
    if order == "skip":
        coords.extend([0]*3)
    events.extend(f"a{j}=p{i}" for i, j in enumerate(coords))
    return [*events, f"{previous}=eval", "END"]


def render_sumcheck(repo, events):
    rows = []
    for widths, order in [([3, 4, 5], "sample"), ([3, 4, 5], "reverse"),
                          ([5], "reverse"), ([61, 5, 5], "skip")]:
        rows.extend(trace(widths, order))
    require(events.splitlines() == rows, "Unexpected sumcheck round or point equations")
    code = (repo / "crates/recursion/circuit/src/sumcheck.rs").read_text()
    for marker in ["proof.univariate_polys.iter().skip(1)", "proof.point_and_eval.0.len()",
                   "assert!(n > SKIP_BITS,", "n - SKIP_BITS + 1",
                   "skip.coefficients.len(), SKIP_POLY_LEN", "round_poly.coefficients.len(), 5",
                   "point.extend(std::iter::repeat_n(r0, SKIP_BITS))"]:
        require(marker in code, f"Unrecognized sumcheck shape check {marker}")
    print("PASS partial sumcheck, two challenge orders and zerocheck skip on both stages", flush=True)
    return (ROOT / "scripts/recursion/Sumcheck.lean.in").read_text()
