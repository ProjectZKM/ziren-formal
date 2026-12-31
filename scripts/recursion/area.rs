use super::*;
use std::collections::BTreeMap;

struct Batch {
    batch_evaluations: Vec<Vec<()>>,
}

struct Prefixes<F> {
    col_prefix_sums: Vec<Vec<F>>,
}

fn scan<C: CircuitConfig>(
    builder: &mut Builder<C>,
    row_counts: Vec<Vec<Felt<C::F>>>,
    padding_row_heights: Vec<Vec<Felt<C::F>>>,
    prefix_sum_felts: Vec<Felt<C::F>>,
    params: Prefixes<Felt<C::F>>,
) {
    let column_counts = [vec![2, 1], vec![1]];
    let pcs_proof = Batch {
        batch_evaluations: vec![vec![(); 2], vec![(); 3]],
    };
    let round_stripes: Option<&[usize]> = None;
    let log_stacking_height = 3;
    // @scan
}

pub(super) fn run() {
    println!("-- AREA MODULE");
    for stage in [RecursionProgramType::Compress, RecursionProgramType::Shrink] {
        let mut b = Builder::<InnerConfig>::new(stage);
        let mut names = BTreeMap::new();
        let mut fresh = |s: String| {
            let x: Reg = b.uninit();
            assert!(names.insert(x.idx, s).is_none());
            x
        };
        let rows = vec![
            vec![fresh("x".into()), fresh("y".into())],
            vec![fresh("z".into())],
        ];
        let pads = vec![
            vec![fresh("u".into())],
            vec![fresh("v".into()), fresh("w".into())],
        ];
        let felts = (0..7).map(|i| fresh(format!("p{i}"))).collect();
        let last = (0..6).map(|i| fresh(format!("b{i}"))).collect();
        scan(
            &mut b,
            rows,
            pads,
            felts,
            Prefixes {
                col_prefix_sums: vec![last],
            },
        );
        super::bounds::print_ops(&b.into_operations().vec, names);
    }
}
