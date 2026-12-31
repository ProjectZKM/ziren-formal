//! Lossless scalar operation stream. Rust and Lean share no expression printer.
use p3_field::PrimeField32;
use zkm_recursion_compiler::{config::InnerConfig, ir::DslIr};

pub fn instruction(op: &DslIr<InnerConfig>) -> String {
    use DslIr::*;
    match op {
        ImmF(z, k) => format!("set {} imm #{}", z.idx, k.as_canonical_u32()),
        AddF(z, x, y) => format!("set {} add {} {}", z.idx, x.idx, y.idx),
        AddFI(z, x, k) => format!("set {} add {} #{}", z.idx, x.idx, k.as_canonical_u32()),
        SubF(z, x, y) => format!("set {} sub {} {}", z.idx, x.idx, y.idx),
        SubFI(z, x, k) => format!("set {} sub {} #{}", z.idx, x.idx, k.as_canonical_u32()),
        SubFIN(z, k, y) => format!("set {} sub #{} {}", z.idx, k.as_canonical_u32(), y.idx),
        MulF(z, x, y) => format!("set {} mul {} {}", z.idx, x.idx, y.idx),
        MulFI(z, x, k) => format!("set {} mul {} #{}", z.idx, x.idx, k.as_canonical_u32()),
        AssertEqF(x, y) => format!("eq {} {}", x.idx, y.idx),
        AssertEqFI(x, k) => format!("eq {} #{}", x.idx, k.as_canonical_u32()),
        AssertNeFI(x, k) => format!("ne {} #{}", x.idx, k.as_canonical_u32()),
        _ => panic!("unsupported scalar operation {op:?}"),
    }
}
