// Built as a binary in a temporary copy of zkm-recursion-compiler.
mod builder_ir;
use p3_koala_bear::KoalaBear;
use std::{borrow::Borrow, collections::BTreeMap};
use zkm_primitives::types::RecursionProgramType;
use zkm_recursion_compiler::{
    config::InnerConfig,
    ir::{Builder, DslIr, Felt},
};
use zkm_recursion_core::air::{RecursionPublicValues, RECURSIVE_PROOF_NUM_PV_ELTS};

mod checks {
    include!("checks.rs");
}

mod complete {
    include!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../circuit/src/machine/complete.rs"
    ));
}

type Register = Felt<KoalaBear>;
type Values = RecursionPublicValues<Register>;
type Op = DslIr<InnerConfig>;

// Use the actual public-value layout. Every slot is distinct, including the
// completion argument and the public is_complete field. Fail on unbound reads.
fn inputs(p: &Values, flag: Register) -> BTreeMap<u32, String> {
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
    names
}

fn main() {
    let mut builder = Builder::<InnerConfig>::new(RecursionProgramType::Compress);
    let slots: [Register; RECURSIVE_PROOF_NUM_PV_ELTS] = std::array::from_fn(|_| builder.uninit());
    let p: &Values = slots.as_slice().borrow();
    let flag = builder.uninit();
    complete::assert_complete(&mut builder, p, flag);
    let ops = builder.into_operations().vec;
    checks::check(&ops, &slots, flag);
    for (i, label) in inputs(p, flag) {
        println!("in {i} {label}");
    }
    for op in &ops {
        println!("{}", builder_ir::instruction(op));
    }
    println!("end {}", ops.len());
}
