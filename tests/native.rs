// Compare the original Rust bodies, the projected Hax input and independent byte oracles.
use p3_field::PrimeField32;
use p3_koala_bear::KoalaBear as F;
use whir_gc::binary_tape::{KbOp, KB_PRIME};
use zkm_prover::utils::words_to_bytes_be;

fn arithmetic(a: u32, b: u32) {
    let (x, y) = (F::new(a), F::new(b));
    for (op, value) in [(KbOp::Add, x + y), (KbOp::Sub, x - y), (KbOp::Mul, x * y)] {
        let got = op.apply(u128::from(a), u128::from(b));
        assert_eq!(got, u128::from(value.as_canonical_u32()));
        assert!(got < KB_PRIME);
    }
}

fn encoding(key: [u32; 8], heights: [u64; 8]) {
    let oracle = std::array::from_fn(|i| (key[i / 4] >> (24 - (i % 4) * 8)) as u8);
    assert_eq!(words_to_bytes_be(&key), oracle);
    assert_eq!(original_metis_aggregation::vkey_commitment(&key).0, oracle);
    assert_eq!(metis_aggregation::vkey_commitment(&key), oracle);

    let selected = [heights[0], heights[5], heights[2], heights[7]];
    let expected = std::array::from_fn(|i| (selected[i / 8] >> (56 - (i % 8) * 8)) as u8);
    macro_rules! record {
        ($lib:ident, $i:expr, $($field:ident),*) => {
            $lib::DaPublicValues {
                startHeight: heights[$i],
                endHeight: heights[$i + 1],
                startExecutionTime: heights[$i + 2],
                endExecutionTime: heights[$i + 3],
                $($field: Default::default(),)*
            }
        };
    }
    let native = |i: usize| {
        record!(
            original_metis_da,
            i,
            network,
            scheduleCommitment,
            protocolVersion,
            daCodecVersion,
            batch,
            parentBlockId,
            lastBlockId,
            replay,
            authListCommitment,
            blobCount
        )
    };
    assert_eq!(
        original_metis_aggregation::range_word(&native(0), &native(4)).0,
        expected
    );
    assert_eq!(
        metis_aggregation::range_word(&record!(metis_da, 0,), &record!(metis_da, 4,)),
        expected
    );
}

fn main() {
    let p = KB_PRIME as u32;
    let edges = [0, 1, 2, p / 2, p - 2, p - 1];
    for a in edges {
        for b in edges {
            arithmetic(a, b);
        }
    }
    encoding([0; 8], [0; 8]);
    encoding([u32::MAX; 8], [u64::MAX; 8]);
    encoding(
        [0x01020304, 0, 1, 2, 3, 4, 5, 0x80000001],
        [1, 2, 3, 4, 5, 6, 7, 8],
    );
    let mut state = 0x4d595df4d0f33173_u64;
    let mut sample = || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    };
    for _ in 0..10_000 {
        arithmetic((sample() as u32) % p, (sample() as u32) % p);
        encoding(
            std::array::from_fn(|_| sample() as u32),
            std::array::from_fn(|_| sample()),
        );
    }
    println!("PASS 10036 canonical pairs x 3 operations, 10003 key and range vectors");
}
