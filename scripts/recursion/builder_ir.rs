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

use p3_koala_bear::KoalaBear;
use std::collections::BTreeMap;
use zkm_recursion_compiler::ir::Felt;
use zkm_recursion_core::air::RecursionPublicValues;

type Register = Felt<KoalaBear>;
type Values = RecursionPublicValues<Register>;

// Map the actual public-value registers to boundary fields and the completion argument.
pub fn emit(p: &Values, flag: Register, ops: &[DslIr<InnerConfig>]) {
    let mut names = BTreeMap::new();
    let mut bind = |r: Register, name: String| assert!(names.insert(r.idx, name).is_none());
    bind(flag, "flag".into());
    macro_rules! scalar {
        ($($field:ident),+) => {
            $(bind(p.$field, format!("p.{}", stringify!($field)));)+
        };
    }
    macro_rules! words {
        ($field:ident, $size:literal) => {{
            let entries: &[Register; $size] = &p.$field;
            for (i, &r) in entries.iter().enumerate() {
                bind(r, format!("p.{} {i}", stringify!($field)));
            }
        }};
    }
    scalar!(
        next_pc,
        start_shard,
        next_shard,
        contains_execution_shard,
        start_execution_shard,
        global_pow_witness
    );
    words!(start_reconstruct_deferred_digest, 8);
    words!(end_reconstruct_deferred_digest, 8);
    words!(deferred_proofs_digest, 8);
    words!(global_chain_start, 8);
    words!(global_chain_end, 8);
    words!(global_h_star, 8);
    words!(global_sum, 5);
    for (i, label) in names {
        println!("in {i} {label}");
    }
    for op in ops {
        println!("{}", instruction(op));
    }
    println!("end {}", ops.len());
}
