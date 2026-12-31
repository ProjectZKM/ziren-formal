use super::sumcheck::{expressions, Trace, B, E};
use super::*;
use crate::jagged_circuit::RecursiveStackedPcsProof;
use crate::recursive_stacked_pcs::{RecursiveMultilinearPcsVerifier, RecursiveStackedPcsVerifier};
use std::collections::BTreeMap;

struct Recorder {
    height: usize,
    point: Vec<E>,
    calls: Cell<usize>,
}

impl RecursiveMultilinearPcsVerifier<InnerConfig, Trace> for Recorder {
    type Commitment = usize;
    type Proof = Vec<Vec<E>>;

    fn verify_untrusted_evaluations(
        &self,
        _: &mut B,
        commitments: &[usize],
        stack_point: &[E],
        batches: &[Vec<E>],
        proof: &Self::Proof,
        trace: &mut Trace,
    ) {
        self.calls.set(self.calls.get() + 1);
        let n = proof.iter().map(Vec::len).sum::<usize>();
        let total = self.height + n.next_power_of_two().ilog2() as usize;
        assert_eq!(trace.rounds.len(), total.saturating_sub(self.point.len()));
        let mut full = self.point.clone();
        full.extend(trace.rounds.iter().map(|r| r.1));
        assert_eq!(stack_point, &full[..self.height]);
        assert_eq!(batches, proof);
        assert_eq!(commitments, (0..proof.len()).collect::<Vec<_>>());
    }

    fn observe_commitment(&self, _: &mut B, _: &mut Trace, _: &usize) {
        unreachable!()
    }
}

fn check(stage: RecursionProgramType, len: usize, widths: &[usize]) -> String {
    let mut b = B::new(stage);
    let point: Vec<E> = (0..len).map(|_| b.uninit()).collect();
    let value: E = b.uninit();
    let batches: Vec<Vec<E>> = widths
        .iter()
        .map(|&w| (0..w).map(|_| b.uninit()).collect())
        .collect();
    let commitments = (0..widths.len()).collect::<Vec<_>>();
    let proof = RecursiveStackedPcsProof {
        batch_evaluations: batches.clone(),
        pcs_proof: batches,
    };
    let pcs = RecursiveStackedPcsVerifier::new(
        Recorder {
            height: 3,
            point: point.clone(),
            calls: Cell::new(0),
        },
        3,
    );
    let mut trace = Trace::default();
    pcs.verify_untrusted_evaluation::<InnerConfig, Trace>(
        &mut b,
        &commitments,
        &point,
        &proof,
        value.into(),
        &mut trace,
    );
    assert_eq!(pcs.recursive_pcs_verifier.calls.get(), 1);
    let mut names = BTreeMap::from([(value.idx, "y".to_string())]);
    for (i, x) in point
        .iter()
        .chain(trace.rounds.iter().map(|r| &r.1))
        .enumerate()
    {
        names.insert(x.idx, format!("p{i}"));
    }
    for (i, x) in proof.pcs_proof.iter().flatten().enumerate() {
        names.insert(x.idx, format!("v{i}"));
    }
    let (eq, obs) = expressions(&b.into_operations().vec, names);
    assert_eq!(eq.len(), 1);
    assert!(obs.is_empty());
    eq[0].clone()
}

pub(super) fn run() {
    println!("-- STACK MODULE");
    for (len, widths) in [
        (1, vec![]),
        (3, vec![1]),
        (2, vec![1, 2]),
        (4, vec![2, 0, 3]),
        (6, vec![1, 1]),
    ] {
        let eq = check(RecursionProgramType::Compress, len, &widths);
        assert_eq!(eq, check(RecursionProgramType::Shrink, len, &widths));
        println!("{eq}");
    }
}
