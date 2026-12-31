// Native semantics of the emitted instructions, independent of the Lean renderer.
use super::{DslIr, KoalaBear as F, Op, RecursionPublicValues, Register};
use p3_field::PrimeCharacteristicRing;

type Values = RecursionPublicValues<F>;

fn evaluate(ops: &[Op], slots: &[Register], flag: Register, p: &Values, c: F) -> Vec<usize> {
    let mut regs = vec![F::ZERO; flag.idx as usize + ops.len() + 1];
    for (slot, value) in slots.iter().zip(p.as_array()) {
        regs[slot.idx as usize] = value;
    }
    regs[flag.idx as usize] = c;

    let mut failed = Vec::new();
    let mut index = 0;
    for op in ops {
        let get = |r: &Register| regs[r.idx as usize];
        match op {
            DslIr::SubF(z, x, y) => regs[z.idx as usize] = get(x) - get(y),
            DslIr::SubFI(z, x, y) => regs[z.idx as usize] = get(x) - *y,
            DslIr::MulF(z, x, y) => regs[z.idx as usize] = get(x) * get(y),
            DslIr::AssertEqFI(x, y) | DslIr::AssertNeFI(x, y) => {
                let equal = get(x) == *y;
                if equal != matches!(op, DslIr::AssertEqFI(..)) {
                    failed.push(index);
                }
                index += 1;
            }
            _ => panic!("unsupported instruction {op:?}"),
        }
    }
    assert_eq!(index, 43);
    failed
}

pub fn check(ops: &[Op], slots: &[Register], flag: Register) {
    let two = F::ONE + F::ONE;
    let valid = Values {
        start_shard: F::ONE,
        next_shard: two,
        contains_execution_shard: F::ONE,
        start_execution_shard: F::ONE,
        global_pow_witness: two,
        global_chain_start: [two; 8],
        global_chain_end: [two; 8],
        global_h_star: [two; 8],
        deferred_proofs_digest: [F::ONE; 8],
        end_reconstruct_deferred_digest: [F::ONE; 8],
        ..Default::default()
    };
    let run = |p: &Values, c| evaluate(ops, slots, flag, p, c);
    assert!(run(&valid, F::ONE).is_empty(), "valid completion rejected");
    assert_eq!(run(&valid, two), [0]);

    // Each change must fail exactly one distinct comparison with the flag set.
    let mut seen = [false; 43];
    seen[0] = true;
    let mut single = |p: Values| {
        let failures = run(&p, F::ONE);
        assert_eq!(failures.len(), 1);
        assert!(!seen[failures[0]]);
        seen[failures[0]] = true;
        assert!(run(&p, F::ZERO).is_empty());
    };
    single(Values {
        next_pc: F::ONE,
        ..valid
    });
    single(Values {
        start_shard: F::ZERO,
        ..valid
    });
    single(Values {
        next_shard: F::ONE,
        ..valid
    });
    single(Values {
        contains_execution_shard: F::ZERO,
        ..valid
    });
    single(Values {
        start_execution_shard: F::ZERO,
        ..valid
    });
    for i in 0..8 {
        let mut p = valid;
        p.start_reconstruct_deferred_digest[i] = F::ONE;
        single(p);
        let mut p = valid;
        p.end_reconstruct_deferred_digest[i] = F::ZERO;
        single(p);
        let mut p = valid;
        p.global_chain_end[i] = F::ZERO;
        single(p);
        let mut p = valid;
        p.global_h_star[i] = F::ZERO;
        single(p);
        p.global_pow_witness = F::ZERO;
        assert!(run(&p, F::ONE).is_empty());
    }
    for i in 0..5 {
        let mut p = valid;
        p.global_sum[i] = F::ONE;
        single(p);
    }
    assert!(seen.into_iter().all(|hit| hit));
    eprintln!(
        "PASS assert_complete native checks covered {} instructions and all 43 assertions",
        ops.len()
    );
}
