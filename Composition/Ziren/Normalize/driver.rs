//! Installed in a disposable copy of the pinned recursion circuit crate.
use crate::{
    hash::FieldHasherVariable,
    machine::{assert_complete, recursion_public_values_digest},
    CircuitConfig, KoalaBearFriParametersVariable, VerifyingKeyVariable,
};
use itertools::Itertools;
use p3_field::PrimeCharacteristicRing;
use p3_koala_bear::KoalaBear;
use std::{
    array,
    borrow::{Borrow, BorrowMut},
};
use zkm_core_machine::mips::{MipsAir, MAX_LOG_NUMBER_OF_SHARDS};
use zkm_pcs::{
    air::{MachineAir, PublicValues, POSEIDON_NUM_WORDS, ZKM_PROOF_NUM_PV_ELTS},
    koala_bear_poseidon2::KoalaBearPoseidon2,
    StarkMachine, Word,
};
use zkm_primitives::types::RecursionProgramType;
use zkm_recursion_compiler::{
    config::InnerConfig,
    ir::{Builder, DslIr, Felt, SymbolicFelt},
};
use zkm_recursion_core::{
    air::{
        RecursionPublicValues, GLOBAL_SUM_NUM_ELTS, PV_DIGEST_NUM_WORDS,
        RECURSIVE_PROOF_NUM_PV_ELTS,
    },
    DIGEST_SIZE,
};
#[allow(dead_code)]
mod builder_ir;

type Reg = Felt<KoalaBear>;
type Digest = [Reg; DIGEST_SIZE];
type Machine = StarkMachine<KoalaBearPoseidon2, MipsAir<KoalaBear>>;

#[allow(clippy::too_many_arguments, unused_assignments)]
fn project<C, SC, A>(
    builder: &mut Builder<C>,
    machine: &StarkMachine<SC, A>,
    vk_legacy: VerifyingKeyVariable<C, SC>,
    row: Vec<Reg>,
    sum: [Reg; GLOBAL_SUM_NUM_ELTS],
    is_complete: Reg,
    vk_root: Digest,
    global_chain_start: Digest,
    shards_chain_end: Digest,
    flags: u8,
) -> Digest
where
    C: CircuitConfig<F = zkm_pcs::InnerVal, EF = zkm_pcs::InnerChallenge>,
    SC: KoalaBearFriParametersVariable<C, Val = KoalaBear, DigestVariable = Digest>
        + FieldHasherVariable<C>,
    A: MachineAir<KoalaBear>,
{
    let shard_proof_tuples = [()];
    let verify_outputs = vec![(row, sum, ())];
    let per_shard_chip_names = [()];
    let per_shard_contains = [(flags & 1 != 0, flags & 2 != 0, flags & 4 != 0)];
    let has_global_lookups = flags & 8 != 0;
    let is_first_shard: Reg = builder.uninit();
    let global_chain_heads: crate::global_challenge::GlobalChainHeadsVariable<C> =
        array::from_fn(|_| array::from_fn(|_| builder.uninit()));
    // The slicer appends the original source statements and returns the key digest.
}

fn trace(machine: &Machine, flags: u8) {
    let mut b = Builder::<InnerConfig>::new(RecursionProgramType::Core);
    let row = [(); ZKM_PROOF_NUM_PV_ELTS].map(|_| b.uninit());
    let sum = array::from_fn(|_| b.uninit());
    let flag = b.uninit();
    let root = array::from_fn(|_| b.uninit());
    let left = array::from_fn(|_| b.uninit());
    let right = array::from_fn(|_| b.uninit());
    let vk = VerifyingKeyVariable {
        commitment: array::from_fn(|_| b.uninit()),
        pc_start: b.uninit(),
        chip_information: Default::default(),
        chip_ordering: Default::default(),
        prep_name_width_hash_inputs: Default::default(),
    };
    let key = project(
        &mut b,
        machine,
        vk,
        row.to_vec(),
        sum,
        flag,
        root,
        left,
        right,
        flags,
    );
    let ops = b.into_operations().vec;
    use DslIr::*;
    let commits: Vec<_> = ops
        .iter()
        .filter_map(|op| match op {
            CircuitV2CommitPublicValues(p) => Some(p.as_array()),
            _ => None,
        })
        .collect();
    let [out] = commits.as_slice() else {
        panic!("expected exactly one commit")
    };
    assert!(matches!(ops.last(), Some(CircuitV2CommitPublicValues(_))));
    println!("case {flags} {} {}", row.len(), ops.len());
    for (label, slots) in [
        ("core", row.as_slice()),
        ("sum", sum.as_slice()),
        ("key", &key),
        ("root", &root),
        ("left", &left),
        ("right", &right),
        ("flag", &[flag]),
    ] {
        for (i, x) in slots.iter().enumerate() {
            println!("in {} {label} {i}", x.idx);
        }
    }
    // The reader follows scalar definitions backwards from the committed
    // registers. Every live operand must be a declared input or a constant.
    for op in &ops {
        if matches!(
            op,
            ImmF(..)
                | AddFI(..)
                | SubFI(..)
                | AddF(..)
                | SubF(..)
                | MulF(..)
                | MulFI(..)
                | SubFIN(..)
        ) {
            println!("{}", builder_ir::instruction(op));
        }
    }
    for (i, x) in out
        .iter()
        .take(zkm_recursion_core::air::NUM_PV_ELMS_TO_HASH)
        .enumerate()
    {
        println!("out {i} {}", x.idx);
    }
    println!("end");
}

pub fn run() {
    // Check the Core slot convention used by Interface.lean with the same
    // typed Borrow implementation used by the sequential suffix.
    let labels: Vec<_> = (0..ZKM_PROOF_NUM_PV_ELTS).collect();
    let p: &PublicValues<Word<usize>, usize> = labels.as_slice().borrow();
    assert_eq!((p.start_pc, p.next_pc, p.shard), (40, 41, 43));
    assert_eq!(p.previous_init_addr_bits, array::from_fn(|i| 45 + i));
    assert_eq!(p.last_init_addr_bits, array::from_fn(|i| 77 + i));
    assert_eq!(p.previous_finalize_addr_bits, array::from_fn(|i| 109 + i));
    assert_eq!(p.last_finalize_addr_bits, array::from_fn(|i| 141 + i));
    let machine = MipsAir::<KoalaBear>::machine(KoalaBearPoseidon2::default());
    for flags in 0..16 {
        trace(&machine, flags);
    }
}
