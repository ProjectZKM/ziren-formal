//! Lean text of builder operations of the outer configuration. Shared by the probes of this folder.
use p3_bn254_fr::Bn254;
use p3_field::{
    extension::QuinticTrinomialExtensionField, BasedVectorSpace, PrimeField, PrimeField32,
};
use p3_koala_bear::KoalaBear;
use zkm_recursion_compiler::{config::OuterConfig, constraints::Constraint, ir::DslIr};

pub type N = Bn254;
pub type F = KoalaBear;
pub type EF = QuinticTrinomialExtensionField<KoalaBear>;
pub type Op = DslIr<OuterConfig>;

pub fn n(x: &N) -> String {
    x.as_canonical_biguint().to_string()
}

pub fn c(x: &F) -> u32 {
    x.as_canonical_u32()
}

pub fn ext(x: &EF) -> String {
    let k: &[F] = x.as_basis_coefficients_slice();
    assert_eq!(k.len(), 5);
    format!("⟨{}, {}, {}, {}, {}⟩", c(&k[0]), c(&k[1]), c(&k[2]), c(&k[3]), c(&k[4]))
}

pub fn list(xs: impl IntoIterator<Item = u32>) -> String {
    xs.into_iter().map(|x| x.to_string()).collect::<Vec<_>>().join(", ")
}

/// One operation with the name of its variant. Parallel blocks are printed in order.
pub fn operation(op: &Op, out: &mut Vec<String>) {
    use DslIr::*;
    macro_rules! r3 {
        ($name:literal, $a:expr, $b:expr, $c:expr) => {
            format!(".{} {} {} {}", $name, $a.idx, $b.idx, $c.idx)
        };
    }
    macro_rules! r2 {
        ($name:literal, $a:expr, $b:expr) => {
            format!(".{} {} {}", $name, $a.idx, $b.idx)
        };
    }
    let line = match op {
        ImmV(a, k) => format!(".ImmV {} {}", a.idx, n(k)),
        ImmF(a, k) => format!(".ImmF {} {}", a.idx, c(k)),
        ImmE(a, k) => format!(".ImmE {} {}", a.idx, ext(k)),
        AddV(a, b, d) => r3!("AddV", a, b, d),
        AddVI(a, b, k) => format!(".AddVI {} {} {}", a.idx, b.idx, n(k)),
        AddF(a, b, d) => r3!("AddF", a, b, d),
        AddFI(a, b, k) => format!(".AddFI {} {} {}", a.idx, b.idx, c(k)),
        AddE(a, b, d) => r3!("AddE", a, b, d),
        AddEF(a, b, d) => r3!("AddEF", a, b, d),
        AddEFI(a, b, k) => format!(".AddEFI {} {} {}", a.idx, b.idx, c(k)),
        AddEI(a, b, k) => format!(".AddEI {} {} {}", a.idx, b.idx, ext(k)),
        AddEFFI(a, b, k) => format!(".AddEFFI {} {} {}", a.idx, b.idx, ext(k)),
        SubV(a, b, d) => r3!("SubV", a, b, d),
        SubF(a, b, d) => r3!("SubF", a, b, d),
        SubFI(a, b, k) => format!(".SubFI {} {} {}", a.idx, b.idx, c(k)),
        SubFIN(a, k, d) => format!(".SubFIN {} {} {}", a.idx, c(k), d.idx),
        SubE(a, b, d) => r3!("SubE", a, b, d),
        SubEF(a, b, d) => r3!("SubEF", a, b, d),
        SubEI(a, b, k) => format!(".SubEI {} {} {}", a.idx, b.idx, ext(k)),
        SubEIN(a, k, d) => format!(".SubEIN {} {} {}", a.idx, ext(k), d.idx),
        MulV(a, b, d) => r3!("MulV", a, b, d),
        MulVI(a, b, k) => format!(".MulVI {} {} {}", a.idx, b.idx, n(k)),
        MulF(a, b, d) => r3!("MulF", a, b, d),
        MulFI(a, b, k) => format!(".MulFI {} {} {}", a.idx, b.idx, c(k)),
        MulE(a, b, d) => r3!("MulE", a, b, d),
        MulEI(a, b, k) => format!(".MulEI {} {} {}", a.idx, b.idx, ext(k)),
        MulEF(a, b, d) => r3!("MulEF", a, b, d),
        DivFIN(a, k, d) => format!(".DivFIN {} {} {}", a.idx, c(k), d.idx),
        DivF(a, b, d) => r3!("DivF", a, b, d),
        DivEF(a, b, d) => r3!("DivEF", a, b, d),
        DivE(a, b, d) => r3!("DivE", a, b, d),
        DivEIN(a, k, d) => format!(".DivEIN {} {} {}", a.idx, ext(k), d.idx),
        NegE(a, b) => r2!("NegE", a, b),
        CircuitNum2BitsV(value, bits, output) => format!(
            ".CircuitNum2BitsV {} {} [{}]",
            value.idx,
            bits,
            list(output.iter().map(|x| x.idx))
        ),
        CircuitNum2BitsF(value, output) => {
            format!(".CircuitNum2BitsF {} [{}]", value.idx, list(output.iter().map(|x| x.idx)))
        }
        CircuitPoseidon2Permute(s) => {
            format!(".CircuitPoseidon2Permute {} {} {}", s[0].idx, s[1].idx, s[2].idx)
        }
        CircuitPoseidon2PermuteKoalaBear(s) => {
            format!(".CircuitPoseidon2PermuteKoalaBear [{}]", list(s.iter().map(|x| x.idx)))
        }
        CircuitSelectV(b, x, y, o) => {
            format!(".CircuitSelectV {} {} {} {}", b.idx, x.idx, y.idx, o.idx)
        }
        CircuitSelectF(b, x, y, o) => {
            format!(".CircuitSelectF {} {} {} {}", b.idx, x.idx, y.idx, o.idx)
        }
        CircuitSelectE(b, x, y, o) => {
            format!(".CircuitSelectE {} {} {} {}", b.idx, x.idx, y.idx, o.idx)
        }
        CircuitExt2Felt(fs, x) => format!(
            ".CircuitExt2Felt {} {} {} {} {} {}",
            fs[0].idx, fs[1].idx, fs[2].idx, fs[3].idx, fs[4].idx, x.idx
        ),
        AssertEqV(a, b) => r2!("AssertEqV", a, b),
        AssertEqVI(a, k) => format!(".AssertEqVI {} {}", a.idx, n(k)),
        AssertEqF(a, b) => r2!("AssertEqF", a, b),
        AssertEqFI(a, k) => format!(".AssertEqFI {} {}", a.idx, c(k)),
        AssertEqE(a, b) => r2!("AssertEqE", a, b),
        AssertNeF(a, b) => r2!("AssertNeF", a, b),
        AssertNeFI(a, k) => format!(".AssertNeFI {} {}", a.idx, c(k)),
        AssertNeE(a, b) => r2!("AssertNeE", a, b),
        AssertNeEI(a, k) => format!(".AssertNeEI {} {}", a.idx, ext(k)),
        AssertEqEI(a, k) => format!(".AssertEqEI {} {}", a.idx, ext(k)),
        PrintV(a) => format!(".PrintV {}", a.idx),
        PrintF(a) => format!(".PrintF {}", a.idx),
        PrintE(a) => format!(".PrintE {}", a.idx),
        WitnessVar(a, i) => format!(".WitnessVar {} {}", a.idx, i),
        WitnessFelt(a, i) => format!(".WitnessFelt {} {}", a.idx, i),
        WitnessExt(a, i) => format!(".WitnessExt {} {}", a.idx, i),
        CircuitCommitVkeyHash(a) => format!(".CircuitCommitVkeyHash {}", a.idx),
        CircuitCommitCommittedValuesDigest(a) => {
            format!(".CircuitCommitCommittedValuesDigest {}", a.idx)
        }
        CircuitCommitVkRoot(a) => format!(".CircuitCommitVkRoot {}", a.idx),
        CircuitFelts2Ext(fs, x) => format!(
            ".CircuitFelts2Ext {} {} {} {} {} {}",
            fs[0].idx, fs[1].idx, fs[2].idx, fs[3].idx, fs[4].idx, x.idx
        ),
        CycleTracker(_) => ".CycleTracker".into(),
        CycleTrackerV2Enter(_) => ".CycleTrackerV2Enter".into(),
        CycleTrackerV2Exit => ".CycleTrackerV2Exit".into(),
        ReduceE(a) => format!(".ReduceE {}", a.idx),
        CircuitFelt2Var(a, b) => r2!("CircuitFelt2Var", a, b),
        CircuitVar2FieldOrderLimbs(a, limbs) => format!(
            ".CircuitVar2FieldOrderLimbs {} [{}]",
            a.idx,
            list(limbs.iter().map(|x| x.idx))
        ),
        CircuitV2CommitPublicValues(_) => ".CircuitV2CommitPublicValues".into(),
        Parallel(blocks) => {
            for block in blocks {
                for op in block.ops.vec.iter() {
                    operation(op, out);
                }
            }
            return;
        }
        _ => panic!("operation outside the model {op:?}"),
    };
    out.push(line);
}

/// One string of a constraint: a name with its kind, or a decimal number.
fn arg(s: &str) -> String {
    for (prefix, kind) in [("var", "v"), ("felt", "f"), ("ext", "e"), ("backend", "t")] {
        if let Some(rest) = s.strip_prefix(prefix) {
            assert!(!rest.is_empty() && rest.bytes().all(|b| b.is_ascii_digit()), "name {s}");
            return format!("{kind} {rest}");
        }
    }
    assert!(!s.is_empty() && s.bytes().all(|b| b.is_ascii_digit()), "argument {s}");
    format!(".num {s}")
}

pub fn constraint(k: &Constraint) -> String {
    let args = k
        .args
        .iter()
        .map(|a| format!("[{}]", a.iter().map(|s| arg(s)).collect::<Vec<_>>().join(", ")))
        .collect::<Vec<_>>()
        .join(", ");
    format!("⟨.{:?}, [{}]⟩", k.opcode, args)
}
