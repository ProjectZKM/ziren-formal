"""Match the symbolic LogUp transition, including all nested partial sumcheck equations."""
from sources import ROOT, require
from sumcheck import trace


def layer(dim, offset):
    point = [f"p{i}" for i in range(dim)]
    weight = ""
    for i in range(dim):
        factor = f"(((1-p{i})*(1-x{i}))+(p{i}*x{i}))"
        weight = f"({weight}*{factor})" if weight else f"({factor}*1)"
    point.insert(offset, "t")
    return [
        "sum=((n*lambda)+d)",
        *trace([4] * dim, "reverse")[:-1],
        f"eval=({weight}*((((n0*d1)+(n1*d0))*lambda)+(d0*d1)))",
        "observe n0", "observe n1", "observe d0", "observe d1",
        "(n0+((n1-n0)*t))=N", "(d0+((d1-d0)*t))=D",
        " ".join(point), "END",
    ]


def render_logup(repo, events):
    code = (repo / "crates/recursion/circuit/src/zerocheck.rs").read_text()
    require("assert_eq!(a.len(), b.len()," in code, "Missing equality polynomial dimension check")
    expected = [row for dim, offset in [(1, 0), (2, 1), (4, 1)] for row in layer(dim, offset)]
    require(events.splitlines() == expected, "Unexpected LogUp layer, sample order or point")
    print("PASS LogUp-GKR layer, dimensions 1, 2 and 4 on both stages", flush=True)
    return (ROOT / "scripts/recursion/Logup.lean.in").read_text()
