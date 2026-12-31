// Executed with the same empty preceding-round layout as the two ordinary recursive callers.
use super::*;
use crate::chip_opened_values::JaggedAirOpenedValues;
use zkm_pcs::shard_level::round_layout::TraceRoundLayout;
use zkm_recursion_compiler::ir::Ext;

struct Chip<T> {
    preprocessed: JaggedAirOpenedValues<T>,
    main: JaggedAirOpenedValues<T>,
}
struct Openings<T> {
    chips: Vec<Chip<T>>,
}

fn claims<C: CircuitConfig>(
    opened_values: &Openings<Ext<C::F, C::EF>>,
    prep_positions: Vec<usize>,
    insertion_points: &[usize],
    trace_rounds: &TraceRoundLayout,
) -> Vec<Vec<Ext<C::F, C::EF>>> {
    // @claims
}

pub(super) fn run() {
    for stage in [RecursionProgramType::Compress, RecursionProgramType::Shrink] {
        let mut b = Builder::<InnerConfig>::new(stage);
        let openings = Openings {
            chips: [1, 0, 2]
                .into_iter()
                .map(|n| Chip {
                    preprocessed: JaggedAirOpenedValues {
                        local: (0..n).map(|_| b.uninit()).collect(),
                    },
                    main: JaggedAirOpenedValues {
                        local: vec![b.uninit()],
                    },
                })
                .collect(),
        };
        let layout = TraceRoundLayout::from_round_indices(3, Vec::new());
        for cols in [vec![3], vec![3, 6]] {
            let result = claims::<InnerConfig>(&openings, vec![0, 2], &cols, &layout);
            let mut expected = Vec::new();
            if cols.len() == 2 {
                expected.push(&openings.chips[0].preprocessed.local);
                expected.push(&openings.chips[2].preprocessed.local);
            }
            expected.extend(openings.chips.iter().map(|c| &c.main.local));
            assert_eq!(result.len(), expected.len());
            for (row, values) in result.iter().zip(expected) {
                assert_eq!(
                    row.iter().map(|e| e.idx).collect::<Vec<_>>(),
                    values.iter().map(|e| e.idx).collect::<Vec<_>>()
                );
            }
        }
    }
    eprintln!("PASS shard opening order, main only and preprocessed then main");
}
