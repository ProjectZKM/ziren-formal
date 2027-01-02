use super::*;
use crate::challenger::{
    CanObserveVariable, CanSampleBitsVariable, CanSampleVariable, FieldChallengerVariable,
};
use crate::partial_sumcheck::PartialSumcheckProof;
use crate::sumcheck::{verify_sumcheck_with_order, verify_zerocheck_skip_sumcheck, PointOrder};
use crate::univariate::UnivariatePolynomial;
use zkm_recursion_compiler::ir::Ext;

pub(super) type E = Ext<KoalaBear, zkm_pcs::InnerChallenge>;
pub(super) type B = Builder<InnerConfig>;

#[derive(Default)]
pub(super) struct Trace {
    pub(super) observed: Vec<u32>,
    pub(super) rounds: Vec<(Vec<u32>, E)>,
}

impl CanObserveVariable<InnerConfig, Reg> for Trace {
    fn observe(&mut self, _: &mut B, x: Reg) {
        self.observed.push(x.idx);
    }
}
impl CanSampleVariable<InnerConfig, Reg> for Trace {
    fn sample(&mut self, _: &mut B) -> Reg {
        unreachable!()
    }
}
impl CanSampleBitsVariable<InnerConfig, Reg> for Trace {
    fn sample_bits(&mut self, _: &mut B, _: usize) -> Vec<Reg> {
        unreachable!()
    }
}
impl FieldChallengerVariable<InnerConfig, Reg> for Trace {
    fn sample_ext(&mut self, b: &mut B) -> E {
        let alpha = b.uninit();
        self.rounds
            .push((std::mem::take(&mut self.observed), alpha));
        alpha
    }
    fn check_witness(&mut self, _: &mut B, _: usize, _: Reg) {
        unreachable!()
    }
    fn duplexing(&mut self, _: &mut B) {
        unreachable!()
    }
}

fn trace(widths: &[usize], order: Option<PointOrder>, stage: RecursionProgramType) -> Vec<String> {
    use std::collections::BTreeMap;
    let mut b = B::new(stage);
    let n = widths.len();
    let polys: Vec<UnivariatePolynomial<E>> = widths
        .iter()
        .map(|&w| UnivariatePolynomial {
            coefficients: (0..w).map(|_| b.uninit()).collect(),
        })
        .collect();
    let coords = if order.is_some() { n } else { n + 3 };
    let proof = PartialSumcheckProof {
        univariate_polys: polys,
        claimed_sum: b.uninit(),
        point_and_eval: ((0..coords).map(|_| b.uninit()).collect(), b.uninit()),
    };
    let mut log = Trace::default();
    if let Some(direction) = order {
        verify_sumcheck_with_order(&mut b, &mut log, &proof, direction);
    } else {
        verify_zerocheck_skip_sumcheck(&mut b, &mut log, &proof);
    }
    assert!(log.observed.is_empty());
    assert_eq!(log.rounds.len(), n);
    let ops = b.into_operations().vec;
    let mut names = BTreeMap::new();
    let mut bind = |x: E, s| assert!(names.insert(x.idx, s).is_none());
    bind(proof.claimed_sum, "sum".to_string());
    bind(proof.point_and_eval.1, "eval".to_string());
    for (i, &x) in proof.point_and_eval.0.iter().enumerate() {
        bind(x, format!("p{i}"));
    }
    for (i, (p, (_, alpha))) in proof.univariate_polys.iter().zip(&log.rounds).enumerate() {
        bind(*alpha, format!("a{i}"));
        for (j, &x) in p.coefficients.iter().enumerate() {
            bind(x, format!("c{i}_{j}"));
        }
    }
    let (trace, observed) = expressions(&ops, names);
    let mut actual = observed.as_slice();
    for (poly, (seen, _)) in proof.univariate_polys.iter().zip(log.rounds) {
        assert_eq!(seen.len(), poly.coefficients.len() * 5);
        let (expected, rest) = actual.split_at(seen.len());
        assert_eq!(seen, expected);
        actual = rest;
    }
    assert!(actual.is_empty());
    trace
}

/// After the reconstruction, three additions read the five limbs as single felts. Their sums are
/// not used. Returns the operations after them.
pub(super) fn limb_reads<'a>(
    ops: &'a [DslIr<InnerConfig>],
    limbs: &[Reg; 5],
) -> &'a [DslIr<InnerConfig>] {
    for (op, (x, y)) in ops.iter().zip([(0, 1), (2, 3), (4, 4)]) {
        assert!(
            matches!(op, DslIr::AddF(_, a, b) if (a.idx, b.idx) == (limbs[x].idx, limbs[y].idx)),
            "an extension limb is not read as a felt"
        );
    }
    &ops[3..]
}

pub(super) fn expressions(
    mut ops: &[DslIr<InnerConfig>],
    mut names: std::collections::BTreeMap<u32, String>,
) -> (Vec<String>, Vec<u32>) {
    use DslIr::*;
    let mut observed = Vec::new();
    let mut trace = Vec::new();
    while let Some((op, rest)) = ops.split_first() {
        ops = rest;
        let get = |x: &E| &names[&x.idx];
        let (z, rhs) = match op {
            AddE(z, x, y) => (z, format!("({}+{})", get(x), get(y))),
            AssertNeEI(x, k) if *k == zkm_pcs::InnerChallenge::ONE => {
                trace.push(format!("{}!=1", get(x)));
                continue;
            }
            AssertNeEI(x, k) if *k == zkm_pcs::InnerChallenge::ZERO => {
                trace.push(format!("{}!=0", get(x)));
                continue;
            }
            AssertEqEI(x, k) if *k == zkm_pcs::InnerChallenge::ZERO => {
                trace.push(format!("{}=0", get(x)));
                continue;
            }
            NegE(z, x) => (z, format!("(-{})", get(x))),
            DivE(z, x, y) => (z, format!("({}/{})", get(x), get(y))),
            SubEIN(z, k, x) if *k == zkm_pcs::InnerChallenge::ZERO => {
                (z, format!("(0-{})", get(x)))
            }
            AddEF(z, x, y) => (z, format!("({}+f{})", get(x), y.idx)),
            SubEI(z, x, k) if *k == zkm_pcs::InnerChallenge::ONE => (z, format!("({}-1)", get(x))),
            ImmE(z, k) if *k == zkm_pcs::InnerChallenge::ZERO => (z, "0".to_string()),
            ImmE(z, k) if *k == zkm_pcs::InnerChallenge::ONE => (z, "1".to_string()),
            SubE(z, x, y) => (z, format!("({}-{})", get(x), get(y))),
            SubEIN(z, k, x) if *k == zkm_pcs::InnerChallenge::ONE => (z, format!("(1-{})", get(x))),
            MulEI(z, x, k) if *k == zkm_pcs::InnerChallenge::ONE => (z, format!("({}*1)", get(x))),
            MulE(z, x, y) => (z, format!("({}*{})", get(x), get(y))),
            AddEI(z, x, k) if *k == zkm_pcs::InnerChallenge::ZERO => (z, format!("({}+0)", get(x))),
            MulEI(z, x, k) if *k == zkm_pcs::InnerChallenge::ZERO => (z, format!("({}*0)", get(x))),
            MulEI(z, x, k) if *k == zkm_pcs::InnerChallenge::from_u32(16) => {
                (z, format!("({}*16)", get(x)))
            }
            AssertEqE(x, y) => {
                trace.push(format!("{}={}", get(x), get(y)));
                continue;
            }
            CircuitV2Ext2Felt(limbs, x) | CircuitExt2Felt(limbs, x) => {
                observed.extend(limbs.iter().map(|f| f.idx));
                trace.push(format!("observe {}", get(x)));
                if matches!(op, CircuitExt2Felt(..)) {
                    // Shrink also reconstructs each extension element. This trace
                    // treats that local conversion as a single interface.
                    let end = ops
                        .iter()
                        .position(|op| matches!(op,AssertEqE(_,y) if y.idx==x.idx))
                        .unwrap();
                    assert!(ops[..end]
                        .iter()
                        .all(|op| matches!(op, ImmE(..) | AddE(..) | AddEI(..) | MulEF(..))));
                    ops = limb_reads(&ops[end + 1..], limbs);
                }
                continue;
            }
            _ => panic!("unsupported sumcheck instruction {op:?}"),
        };
        assert!(names.insert(z.idx, rhs).is_none());
    }
    (trace, observed)
}

pub(super) fn run() {
    println!("-- SUMCHECK MODULE");
    for (widths, order) in [
        (&[3, 4, 5][..], Some(PointOrder::Sample)),
        (&[3, 4, 5][..], Some(PointOrder::Reversed)),
        (&[5][..], Some(PointOrder::Reversed)),
        (&[61, 5, 5][..], None),
    ] {
        let result = trace(widths, order, RecursionProgramType::Compress);
        assert_eq!(result, trace(widths, order, RecursionProgramType::Shrink));
        println!("{}\nEND", result.join("\n"));
    }
}
