// Keep register identities and field constants. Builder handles carry process
// addresses and play no role in scalar equations.
use super::*;
use std::collections::BTreeMap;

fn dump(width: usize) {
    let mut b = Builder::<InnerConfig>::new(RecursionProgramType::Compress);
    let input: Reg = b.uninit();
    if width == 31 {
        InnerConfig::range_check_felt(
            &mut b,
            input,
            zkm_core_machine::mips::MAX_LOG_NUMBER_OF_SHARDS,
        );
    } else {
        InnerConfig::num2bits(&mut b, input, width);
    }
    let ops = b.into_operations().vec;
    let Some((DslIr::CircuitV2HintBitsF(bits, x), rest)) = ops.split_first() else {
        panic!("missing bits")
    };
    assert_eq!(x.idx, input.idx);
    assert_eq!(bits.len(), width);
    let mut names = BTreeMap::from([(input.idx, "x".to_string())]);
    for (i, word) in bits.iter().enumerate() {
        assert!(names.insert(word.idx, format!("b{i}")).is_none());
    }
    println!("WIDTH {width}");
    print_ops(rest, names);
}

pub(super) fn print_ops(rest: &[DslIr<InnerConfig>], mut names: BTreeMap<u32, String>) {
    for op in rest {
        use DslIr::*;
        let r = |x: &Reg| &names[&x.idx];
        let (z, expr) = match op {
            ImmF(z, k) => (z, k.as_canonical_u32().to_string()),
            SubF(z, x, y) => (z, format!("({} - {})", r(x), r(y))),
            AddF(z, x, y) => (z, format!("({} + {})", r(x), r(y))),
            MulF(z, x, y) => (z, format!("({} * {})", r(x), r(y))),
            AddFI(z, x, k) => (z, format!("({} + {})", r(x), k.as_canonical_u32())),
            MulFI(z, x, k) => (z, format!("({} * {})", r(x), k.as_canonical_u32())),
            SubFI(z, x, k) => (z, format!("({} - {})", r(x), k.as_canonical_u32())),
            AssertEqF(x, y) => {
                println!("{} = {}", r(x), r(y));
                continue;
            }
            AssertEqFI(x, k) => {
                println!("{} = {}", r(x), k.as_canonical_u32());
                continue;
            }
            _ => panic!("unsupported decomposition instruction {op:?}"),
        };
        assert!(names.insert(z.idx, expr).is_none());
    }
}

pub(super) fn run() {
    println!("-- BOUNDS MODULE");
    dump(21);
    dump(31);
}

pub(super) fn heights() {
    use crate::recursive_jagged_pcs::RecursiveJaggedPcsVerifier as Pcs;
    println!("-- HEIGHT MODULE");
    for compress in [true, false] {
        let stage = || {
            if compress {
                RecursionProgramType::Compress
            } else {
                RecursionProgramType::Shrink
            }
        };
        for n in [1, 4, 16, 24] {
            let mut b = Builder::<InnerConfig>::new(stage());
            let input: Reg = b.uninit();
            Pcs::<()>::assert_row_count_le_cube(&mut b, input, n);
            let ops = b.into_operations().vec;
            let Some((DslIr::CircuitV2HintBitsF(bits, x), rest)) = ops.split_first() else {
                panic!("missing row decomposition")
            };
            assert_eq!(x.idx, input.idx);
            assert_eq!(bits.len(), n + 1);
            let mut names = BTreeMap::from([(input.idx, "x".to_string())]);
            for (i, word) in bits.iter().enumerate() {
                assert!(names.insert(word.idx, format!("b{i}")).is_none());
            }
            println!("CUBE {n}");
            print_ops(rest, names);
        }
        for n in 0..=5 {
            let mut b = Builder::<InnerConfig>::new(stage());
            let xs: Vec<Reg> = (0..n).map(|_| b.uninit()).collect();
            Pcs::<()>::assert_even_padding_split(&mut b, &xs);
            let names = xs
                .iter()
                .enumerate()
                .map(|(i, x)| (x.idx, format!("x{i}")))
                .collect();
            println!("PAD {n}");
            print_ops(&b.into_operations().vec, names);
        }
    }
}
