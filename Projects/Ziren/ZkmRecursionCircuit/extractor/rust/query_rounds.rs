//! Inspect the real WHIR verifier's query blocks. The host values specify
//! witness shapes only. All comparisons below use the allocated registers.
use super::sumcheck::{B, E};
use super::*;
use crate::challenger::{
    CanObserveVariable, CanSampleBitsVariable, CanSampleVariable, DuplexChallengerVariable,
    FieldChallengerVariable,
};
use crate::whir_circuit::{
    read_stacked_whir_from_stream, RecursiveStackedWhirProof, RecursiveStackedWhirVerifier,
    RecursiveWhirLeafOpening, RecursiveWhirMerkleOpening,
};
use zkm_pcs::{
    koala_bear_poseidon2::KoalaBearPoseidon2Compress,
    whir::{config::WhirConfig, jagged::whir_config_for_fold_schedule},
    InnerChallenge,
};

type Digest = [Reg; 8];
type Op = DslIr<InnerConfig>;
type Leaf = RecursiveWhirLeafOpening<Reg, E, Digest>;
const STRIPES: [usize; 2] = [1, 3];
const FINAL_LOG: usize = 2;

// Delegate to the actual duplex challenger, recording the registers returned
// to verify. Grinding's internal bit draws are separate from query indices.
struct Recorder {
    inner: DuplexChallengerVariable<InnerConfig>,
    roots: Vec<[u32; 8]>,
    indices: Vec<Vec<u32>>,
    challenges: Vec<u32>,
}

impl CanObserveVariable<InnerConfig, Reg> for Recorder {
    fn observe(&mut self, b: &mut B, x: Reg) {
        CanObserveVariable::observe(&mut self.inner, b, x);
    }
}
impl CanObserveVariable<InnerConfig, Digest> for Recorder {
    fn observe(&mut self, b: &mut B, x: Digest) {
        self.roots.push(x.map(|r| r.idx));
        CanObserveVariable::observe(&mut self.inner, b, x);
    }
}
impl CanSampleVariable<InnerConfig, Reg> for Recorder {
    fn sample(&mut self, b: &mut B) -> Reg {
        CanSampleVariable::sample(&mut self.inner, b)
    }
}
impl CanSampleBitsVariable<InnerConfig, Reg> for Recorder {
    fn sample_bits(&mut self, b: &mut B, n: usize) -> Vec<Reg> {
        let bits = CanSampleBitsVariable::sample_bits(&mut self.inner, b, n);
        self.indices.push(bits.iter().map(|r| r.idx).collect());
        bits
    }
}
impl FieldChallengerVariable<InnerConfig, Reg> for Recorder {
    fn sample_ext(&mut self, b: &mut B) -> E {
        let x = self.inner.sample_ext(b);
        self.challenges.push(x.idx);
        x
    }
    fn check_witness(&mut self, b: &mut B, n: usize, witness: Reg) {
        self.inner.check_witness(b, n, witness);
    }
    fn duplexing(&mut self, b: &mut B) {
        self.inner.duplexing(b);
    }
}

fn fixture(
    cfg: &WhirConfig,
) -> RecursiveStackedWhirProof<KoalaBear, InnerChallenge, [KoalaBear; 8]> {
    let f = KoalaBear::ZERO;
    let e = InnerChallenge::ZERO;
    let rounds = &cfg.round_parameters;
    let (last, earlier) = rounds.split_last().unwrap();
    let mut openings = Vec::new();
    for (i, round) in rounds.iter().enumerate() {
        // The oracle queried here packs the current fold into each leaf.
        // Its path indexes the remaining variables and the previous rate.
        let rate = if i == 0 {
            cfg.starting_log_inv_rate
        } else {
            rounds[i - 1].log_inv_rate
        };
        let depth = FINAL_LOG
            + rate
            + rounds[i + 1..]
                .iter()
                .map(|r| r.folding_factor)
                .sum::<usize>();
        let width = 1 << round.folding_factor;
        let count = if i == earlier.len() {
            cfg.final_queries
        } else {
            round.num_queries
        };
        let mut leaves = Vec::new();
        for _ in 0..count {
            let stripes: &[usize] = if i == 0 { &STRIPES } else { &[0] };
            for &n in stripes {
                leaves.push(RecursiveWhirLeafOpening {
                    values: vec![vec![f; width]; n],
                    ef_values: if i == 0 { vec![] } else { vec![e; width] },
                    path: vec![[f; 8]; depth],
                });
            }
        }
        openings.push(RecursiveWhirMerkleOpening { leaves });
    }
    let steps = rounds.iter().map(|r| r.folding_factor).sum::<usize>();
    RecursiveStackedWhirProof {
        round_sumcheck_polys: earlier
            .iter()
            .map(|r| vec![[e; 3]; r.folding_factor])
            .collect(),
        round_ood_answers: earlier.iter().map(|r| vec![e; r.ood_samples]).collect(),
        round_commitments: vec![[f; 8]; earlier.len()],
        round_query_openings: openings,
        final_poly: vec![e; 1 << FINAL_LOG],
        final_sumcheck_polys: vec![[e; 3]; last.folding_factor],
        folding_pow: vec![f; steps + earlier.len()],
        final_pow: f,
        batch_evaluations: STRIPES.iter().map(|&n| vec![e; n]).collect(),
        batch_grinding_witness: f,
    }
}

// Project onto the Merkle instructions. For a folded leaf its base words
// must come from the ordered limb conversions of this very leaf.
fn check_paths(ops: &[Op], bits: &[u32], leaves: &[Leaf], roots: &[Digest]) {
    use DslIr::*;
    let mut conversions = ops.iter().filter_map(|op| match op {
        CircuitV2Ext2Felt(words, x) | CircuitExt2Felt(words, x) => Some((words, x.idx)),
        _ => None,
    });
    let mut path = ops.iter().filter(|op| match op {
        ImmF(_, k) => *k == KoalaBear::ZERO,
        CircuitV2Poseidon2PermuteKoalaBear(_) | Select(..) | AssertEqF(..) => true,
        _ => false,
    });
    assert_eq!(leaves.len(), roots.len());
    for (leaf, root) in leaves.iter().zip(roots) {
        let mut words: Vec<_> = leaf.values.iter().flatten().copied().collect();
        for value in &leaf.ef_values {
            let (limbs, id) = conversions.next().expect("missing folded leaf limbs");
            assert_eq!(id, value.idx);
            words.extend_from_slice(limbs);
        }
        let mut state = [0u32; 16];
        for lane in &mut state {
            let Some(ImmF(x, _)) = path.next() else {
                panic!("missing initial sponge lane")
            };
            *lane = x.idx;
        }
        for chunk in words.chunks(8) {
            for (slot, word) in state.iter_mut().zip(chunk) {
                *slot = word.idx;
            }
            let Some(CircuitV2Poseidon2PermuteKoalaBear(pair)) = path.next() else {
                panic!("missing leaf hash")
            };
            assert_eq!(pair.1.map(|x| x.idx), state);
            state = pair.0.map(|x| x.idx);
        }
        assert_eq!(leaf.path.len(), bits.len());
        for (&bit, sibling) in bits.iter().zip(&leaf.path) {
            let mut selected = [0u32; 16];
            for i in 0..8 {
                let Some(Select(b, left, right, x, y)) = path.next() else {
                    panic!("missing path selection")
                };
                assert_eq!((b.idx, x.idx, y.idx), (bit, state[i], sibling[i].idx));
                selected[i] = left.idx;
                selected[8 + i] = right.idx;
            }
            let Some(CircuitV2Poseidon2PermuteKoalaBear(pair)) = path.next() else {
                panic!("missing path compression")
            };
            assert_eq!(pair.1.map(|x| x.idx), selected);
            state = pair.0.map(|x| x.idx);
        }
        for (expected, target) in state.iter().zip(root) {
            let Some(AssertEqF(x, y)) = path.next() else {
                panic!("missing root binding")
            };
            assert_eq!((x.idx, y.idx), (*expected, target.idx));
        }
    }
    assert!(path.next().is_none() && conversions.next().is_none());
}

// Backward slice through the query's arithmetic. This checks data flow at
// the final equality, leaving arithmetic identities to the Lean proofs.
fn inputs(ops: &[Op], output: u32) -> BTreeSet<u32> {
    use DslIr::*;
    let mut live = BTreeSet::from([output]);
    for op in ops.iter().rev() {
        let (dst, a, b) = match op {
            AddE(z, x, y) | SubE(z, x, y) | MulE(z, x, y) => (z.idx, x.idx, y.idx),
            MulEF(z, x, y) | AddEF(z, x, y) => (z.idx, x.idx, y.idx),
            MulF(z, x, y) => (z.idx, x.idx, y.idx),
            AddEI(z, x, _) | MulEI(z, x, _) | SubEIN(z, _, x) => (z.idx, x.idx, x.idx),
            MulFI(z, x, _) | AddFI(z, x, _) => (z.idx, x.idx, x.idx),
            AddEFFI(z, x, _) => (z.idx, x.idx, x.idx),
            _ => continue,
        };
        if live.remove(&dst) {
            live.extend([a, b]);
        }
    }
    live
}

fn check<HV: FieldHasherVariable<InnerConfig, DigestVariable = Digest>>(
    stage: RecursionProgramType,
    folds: &[usize],
) {
    let height = folds.iter().sum::<usize>() + FINAL_LOG;
    let mut config = whir_config_for_fold_schedule(height, folds, FINAL_LOG);
    for (i, round) in config.round_parameters.iter_mut().enumerate() {
        round.num_queries = 2 + i;
    }
    let mut b = B::new(stage);
    let original: [Digest; 2] = std::array::from_fn(|_| std::array::from_fn(|_| b.uninit()));
    let point: Vec<E> = (0..height).map(|_| b.uninit()).collect();
    let proof = read_stacked_whir_from_stream(&fixture(&config), &mut b);
    let mut recorder = Recorder {
        inner: DuplexChallengerVariable::new(&mut b),
        roots: vec![],
        indices: vec![],
        challenges: vec![],
    };
    let verifier = RecursiveStackedWhirVerifier::<HV> {
        config,
        log_stacking_height: height as u32,
        _hasher: std::marker::PhantomData,
    };
    verifier.verify::<InnerConfig, _, HV>(
        &mut b,
        &original,
        &STRIPES,
        &point,
        &proof.batch_evaluations,
        &proof,
        &mut recorder,
    );
    let expected: Vec<_> = proof
        .round_commitments
        .iter()
        .map(|d| d.map(|r| r.idx))
        .collect();
    assert_eq!(recorder.roots, expected);
    let ops = b.into_operations().vec;
    let mut rounds = ops.iter().filter_map(|op| match op {
        Op::Parallel(blocks) => Some(blocks),
        _ => None,
    });
    let mut indices = recorder.indices.iter();
    for (i, opening) in proof.round_query_openings.iter().enumerate() {
        let roots: &[Digest] = if i == 0 {
            &original
        } else {
            &proof.round_commitments[i - 1..i]
        };
        let blocks = rounds.next().expect("missing query round");
        assert_eq!(blocks.len() * roots.len(), opening.leaves.len());
        for (block, leaves) in blocks.iter().zip(opening.leaves.chunks_exact(roots.len())) {
            let bits = indices.next().expect("missing sampled query");
            let ops = &block.ops.vec;
            check_paths(ops, bits, leaves, roots);
            if i + 1 == folds.len() {
                let Some(Op::AssertEqE(folded, evaluated)) = ops.last() else {
                    panic!("missing final query equality")
                };
                let lhs = inputs(ops, folded.idx);
                for leaf in leaves {
                    assert!(leaf.values.iter().flatten().all(|x| lhs.contains(&x.idx)));
                    assert!(leaf.ef_values.iter().all(|x| lhs.contains(&x.idx)));
                }
                let challenges = &recorder.challenges;
                assert!(challenges[challenges.len() - folds[i]..]
                    .iter()
                    .all(|x| lhs.contains(x)));
                let rhs = inputs(ops, evaluated.idx);
                assert!(proof.final_poly.iter().all(|x| rhs.contains(&x.idx)));
                assert!(bits.iter().all(|x| rhs.contains(x)));
            }
        }
    }
    assert!(rounds.next().is_none() && indices.next().is_none());
}

pub(super) fn run() {
    for folds in [&[2][..], &[2, 1, 2][..]] {
        check::<KoalaBearPoseidon2>(RecursionProgramType::Compress, folds);
        check::<KoalaBearPoseidon2Compress>(RecursionProgramType::Shrink, folds);
    }
    eprintln!("PASS WHIR single and mixed rounds, query indices, leaf paths and roots in both inner rings");
}
