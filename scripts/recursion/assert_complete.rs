// Built as a binary in a temporary copy of zkm-recursion-compiler.
use p3_field::PrimeField32;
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

// Preserve the builder's register definitions and assertion order. No
// simplification, evaluation or branching on a concrete public value.
fn render(p: &Values, flag: Register, ops: &[Op]) {
    use DslIr::*;
    let mut names = inputs(p, flag);
    let mut checks = Vec::new();
    println!("-- Generated from Ziren's assert_complete by scripts/recursion/assert_complete.rs.");
    println!("module\n\npublic import Lib.FeltAssertion\npublic import Spec.Ziren.BoundaryValues\n\n@[expose] public section\n");
    println!("namespace zkm_recursion_circuit.machine\n");
    println!("def assert_complete {{F : Type}} [OfNat F 0] [OfNat F 1] [Sub F] [Mul F]");
    println!("    (p : Spec.Ziren.BoundaryValues F) (flag : F) : List (FeltAssertion F) :=");
    for op in ops {
        let read = |r: &Register| &names[&r.idx];
        let (dst, rhs) = match op {
            SubF(z, x, y) => (z, format!("{} - {}", read(x), read(y))),
            SubFI(z, x, y) => (z, format!("{} - {}", read(x), y.as_canonical_u32())),
            MulF(z, x, y) => (z, format!("{} * {}", read(x), read(y))),
            AssertEqFI(x, k) | AssertNeFI(x, k) => {
                let kind = if matches!(op, AssertEqFI(..)) {
                    "eq"
                } else {
                    "ne"
                };
                checks.push(format!(".{kind} ({}) {}", read(x), k.as_canonical_u32()));
                continue;
            }
            _ => panic!("unsupported instruction {op:?}"),
        };
        assert!(dst.idx > flag.idx, "overwritten input");
        let name = format!("r{}", dst.idx);
        println!("  let {name} := {rhs}");
        assert!(names.insert(dst.idx, name).is_none(), "redefined register");
    }
    assert_eq!(checks.len(), 43, "review changed assertion set");
    println!(
        "  [ {} ]\n\nend zkm_recursion_circuit.machine",
        checks.join(",\n    ")
    );
}

fn main() {
    let mut builder = Builder::<InnerConfig>::new(RecursionProgramType::Compress);
    let slots: [Register; RECURSIVE_PROOF_NUM_PV_ELTS] = std::array::from_fn(|_| builder.uninit());
    let p: &Values = slots.as_slice().borrow();
    let flag = builder.uninit();
    complete::assert_complete(&mut builder, p, flag);
    let ops = builder.into_operations().vec;
    checks::check(&ops, &slots, flag);
    render(p, flag, &ops);
}
