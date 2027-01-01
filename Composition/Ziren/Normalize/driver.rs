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
    is_first_shard: Reg,
    global_chain_heads: crate::global_challenge::GlobalChainHeadsVariable<C>,
) -> (Digest, Option<Digest>, usize)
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
    let mut formal_origin: Option<Digest> = None;
    let formal_end: usize;
    // The slicer appends the original source statements. It records the lane origin
    // where the source binds it and the length of the stream before the completion
    // checks, and returns both with the key digest.
}

/// Replays the pinned 16-bit range check on the same registers. Returns its
/// operand and the number of instructions it takes.
fn range(ops: &[DslIr<InnerConfig>]) -> (Reg, usize) {
    use DslIr::*;
    let CircuitV2HintBitsF(words, input) = &ops[0] else {
        unreachable!()
    };
    let mut b = Builder::<InnerConfig>::new(RecursionProgramType::Core);
    let first: Reg = b.uninit();
    for _ in first.idx + 1..words[0].idx {
        let _: Reg = b.uninit();
    }
    InnerConfig::range_check_felt(&mut b, *input, MAX_LOG_NUMBER_OF_SHARDS);
    let expected = b.into_operations().vec;
    assert!(ops.len() >= expected.len(), "truncated range check");
    for (a, b) in ops.iter().zip(&expected) {
        let same = match (a, b) {
            (CircuitV2HintBitsF(v, x), CircuitV2HintBitsF(w, y)) => {
                x.idx == y.idx && v.iter().map(|r| r.idx).eq(w.iter().map(|r| r.idx))
            }
            _ => builder_ir::instruction(a) == builder_ir::instruction(b),
        };
        assert!(same, "unexpected range instruction {a:?}, expected {b:?}");
    }
    (*input, expected.len())
}

/// The key digest is the sponge over the commitment followed by the entry PC.
fn check_key(ops: &[DslIr<InnerConfig>], commitment: &Digest, pc_start: Reg, key: &Digest) {
    let blocks: Vec<_> = ops
        .iter()
        .filter_map(|op| match op {
            DslIr::CircuitV2Poseidon2PermuteKoalaBear(data) => Some(**data),
            _ => None,
        })
        .collect();
    let zeros: Vec<_> = ops
        .iter()
        .filter_map(|op| match op {
            DslIr::ImmF(x, k) if *k == KoalaBear::ZERO => Some(x.idx),
            _ => None,
        })
        .collect();
    let ids = |r: &[Reg]| r.iter().map(|x| x.idx).collect::<Vec<_>>();
    let found = blocks.windows(2).any(|w| {
        let ((mid, first), (out, last)) = (w[0], w[1]);
        ids(&first[..8]) == ids(commitment)
            && first[8..].iter().all(|x| zeros.contains(&x.idx))
            && last[0].idx == pc_start.idx
            && ids(&last[1..]) == ids(&mid[1..])
            && ids(&out[..8]) == ids(key)
    });
    assert!(found, "key digest is not the hash of the commitment and entry PC");
}

fn trace(machine: &Machine, flags: u8) {
    let mut b = Builder::<InnerConfig>::new(RecursionProgramType::Core);
    let row = [(); ZKM_PROOF_NUM_PV_ELTS].map(|_| b.uninit());
    let sum = array::from_fn(|_| b.uninit());
    let flag = b.uninit();
    let root = array::from_fn(|_| b.uninit());
    let left = array::from_fn(|_| b.uninit());
    let right = array::from_fn(|_| b.uninit());
    let first = b.uninit();
    let heads: [Digest; zkm_pcs::logup_gkr::GLOBAL_CHAIN_LANE_COUNT] =
        array::from_fn(|_| array::from_fn(|_| b.uninit()));
    let commitment = array::from_fn(|_| b.uninit());
    let pc_start = b.uninit();
    let vk = VerifyingKeyVariable {
        commitment,
        pc_start,
        chip_information: Default::default(),
        chip_ordering: Default::default(),
        prep_name_width_hash_inputs: Default::default(),
    };
    let (key, origin, end) = project(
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
        first,
        heads,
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
        ("first", &[first]),
        ("entry", &[pc_start]),
        ("heads", &heads.concat()),
        ("origin", origin.as_ref().map_or(&[], |o| o.as_slice())),
    ] {
        for (i, x) in slots.iter().enumerate() {
            println!("in {} {label} {i}", x.idx);
        }
    }
    check_key(&ops, &commitment, pc_start, &key);
    // The reader follows scalar definitions backwards from the committed
    // registers and the assertions. Every live operand must be a declared input
    // or a constant. The completion checks start at the recorded position.
    let mut i = 0;
    while i < ops.len() {
        if i == end {
            println!("completion");
        }
        let op = &ops[i];
        i += 1;
        match op {
            CircuitV2HintBitsF(..) => {
                let (x, n) = range(&ops[i - 1..]);
                i += n - 1;
                assert!(i <= end, "range check among the completion checks");
                println!("range {MAX_LOG_NUMBER_OF_SHARDS} {}", x.idx);
            }
            ImmF(..) | AddFI(..) | SubFI(..) | AddF(..) | SubF(..) | MulF(..) | MulFI(..)
            | SubFIN(..) | AssertEqF(..) | AssertEqFI(..) | AssertNeFI(..) => {
                println!("{}", builder_ir::instruction(op));
            }
            CircuitV2Poseidon2PermuteKoalaBear(..) | CircuitV2CommitPublicValues(..)
            | CycleTrackerV2Enter(..) | CycleTrackerV2Exit => {}
            _ => panic!("instruction outside the scalar model {op:?}"),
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
    assert_eq!((p.exit_code, p.start_next_pc, p.next_next_pc), (42, 175, 176));
    assert_eq!(p.previous_init_addr_bits, array::from_fn(|i| 45 + i));
    assert_eq!(p.last_init_addr_bits, array::from_fn(|i| 77 + i));
    assert_eq!(p.previous_finalize_addr_bits, array::from_fn(|i| 109 + i));
    assert_eq!(p.last_finalize_addr_bits, array::from_fn(|i| 141 + i));
    let machine = MipsAir::<KoalaBear>::machine(KoalaBearPoseidon2::default());
    for flags in 0..16 {
        trace(&machine, flags);
    }
}
