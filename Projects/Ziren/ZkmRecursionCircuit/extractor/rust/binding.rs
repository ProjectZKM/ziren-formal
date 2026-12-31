use super::*;
use std::array;
use zkm_pcs::koala_bear_poseidon2::KoalaBearPoseidon2Compress;

struct Rounds<D, T> {
    original_commitments: Vec<D>,
    modified_commitments: Vec<D>,
    row_counts: Vec<Vec<T>>,
    column_counts: Vec<Vec<usize>>,
}

fn bind<C, HV>(builder: &mut Builder<C>, evaluation_proof: &Rounds<HV::DigestVariable, Felt<C::F>>)
where
    C: CircuitConfig,
    HV: FieldHasherVariable<C>,
    HV::DigestVariable: Copy,
{
    // @bind
}

type D = [Reg; 8];
fn check<HV: FieldHasherVariable<InnerConfig, DigestVariable = D>>(stage: RecursionProgramType) {
    let mut b = Builder::<InnerConfig>::new(stage);
    let mut word = || array::from_fn(|_| b.uninit());
    let rounds = Rounds {
        original_commitments: vec![word(), word(), word()],
        modified_commitments: vec![word(), word(), word()],
        row_counts: vec![
            vec![b.uninit()],
            vec![],
            (0..5).map(|_| b.uninit()).collect(),
        ],
        column_counts: vec![vec![5], vec![], vec![3, 4, 1, 6, 9]],
    };
    bind::<_, HV>(&mut b, &rounds);
    let ops = b.into_operations().vec;
    let mut ops = ops.as_slice();
    for i in [0, 2] {
        let counts = &rounds.column_counts[i];
        let mut literal = |n: usize| {
            let Some((DslIr::ImmF(x, k), rest)) = ops.split_first() else {
                panic!("expected constant")
            };
            assert_eq!(k.as_canonical_u32() as usize, n);
            ops = rest;
            *x
        };
        let mut words = vec![literal(counts.len())];
        words.extend(rounds.row_counts[i].iter().copied());
        words.extend(counts.iter().map(|n| literal(*n)));
        let mut slots: [Reg; N] = [words[0]; N];
        slots[..words.len()].copy_from_slice(&words);
        // Compression is itself a permutation immediately following the hash.
        let (mut sponge, rest) = ops.split_at(16 + words.len().div_ceil(8));
        let (data, hash) = shrink::sponge(&mut sponge, slots.as_slice().borrow());
        assert!(sponge.is_empty());
        ops = rest;
        assert_eq!(data, format!("slice p 0 {}", words.len()));
        let Some((DslIr::CircuitV2Poseidon2PermuteKoalaBear(pair), rest)) = ops.split_first()
        else {
            panic!("missing digest compression")
        };
        assert_eq!(
            pair.1.map(|r| r.idx)[..8],
            rounds.original_commitments[i].map(|r| r.idx)
        );
        assert_eq!(pair.1.map(|r| r.idx)[8..], hash.map(|r| r.idx));
        ops = rest;
        for (x, y) in pair.0[..8].iter().zip(rounds.modified_commitments[i]) {
            let Some((DslIr::AssertEqF(a, b), rest)) = ops.split_first() else {
                panic!("missing commitment check")
            };
            assert_eq!((a.idx, b.idx), (x.idx, y.idx));
            ops = rest;
        }
    }
    assert!(ops.is_empty());
}

pub(super) fn run() {
    check::<KoalaBearPoseidon2>(RecursionProgramType::Compress);
    check::<KoalaBearPoseidon2Compress>(RecursionProgramType::Shrink);
    eprintln!("PASS geometry hash, conditional round binding and both inner rings");
}
