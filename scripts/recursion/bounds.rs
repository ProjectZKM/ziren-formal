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
    for op in rest {
        use DslIr::*;
        let r = |x: &Reg| &names[&x.idx];
        let (z, expr) = match op {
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
