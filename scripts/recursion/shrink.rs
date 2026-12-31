// Included in the temporary formal_callers module.
use super::*;
use crate::machine::root_public_values_digest;
use zkm_pcs::koala_bear_poseidon2::KoalaBearPoseidon2Compress;

type Op = DslIr<InnerConfig>;

struct Legacy {
    commitment: [Reg; 8],
    pc_start: Reg,
}

fn tail<C, SC>(
    builder: &mut Builder<C>,
    public_values_raw: [Reg; N],
    vk_root: Option<[Reg; 8]>,
    output_digest_kind: PublicValuesOutputDigest,
    imm: bool,
) where
    C: CircuitConfig<F = zkm_pcs::InnerVal, EF = zkm_pcs::InnerChallenge>,
    SC: KoalaBearFriParametersVariable<C, Val = KoalaBear, DigestVariable = [Reg; 8]>
        + FieldHasherVariable<C>,
{
    let vk_legacy = Legacy {
        commitment: std::array::from_fn(|_| builder.uninit()),
        pc_start: builder.uninit(),
    };
    let zkm_imm_wrap_vk_mode = || imm;
    // @tail
}

fn zero(ops: &mut &[Op]) -> Reg {
    let (op, rest) = ops.split_first().unwrap();
    *ops = rest;
    match op {
        Op::ImmF(x, k) if *k == KoalaBear::ZERO => *x,
        _ => panic!("expected zero, found {op:?}"),
    }
}

// Recognize a padding-free sponge by its register flow. The first eight
// lanes take successive row words. All untouched lanes must carry over.
pub(super) fn sponge(ops: &mut &[Op], row: &Row) -> (String, [Reg; 8]) {
    let mut state: [Reg; 16] = std::array::from_fn(|_| zero(ops));
    let mut lanes = Vec::new();
    let mut rate = 8;
    while let Some((Op::CircuitV2Poseidon2PermuteKoalaBear(data), rest)) = ops.split_first() {
        assert_eq!(rate, 8, "short block before the end");
        let (out, input) = **data;
        rate = (0..8).take_while(|&i| input[i].idx != state[i].idx).count();
        assert!(rate > 0);
        for i in rate..16 {
            assert_eq!(input[i].idx, state[i].idx);
        }
        lanes.extend(input[..rate].iter().map(|&r| slot(row, r)));
        state = out;
        *ops = rest;
    }
    assert!(!lanes.is_empty());
    let words = lanes
        .chunk_by(|x, y| *x + 1 == *y)
        .map(|run| format!("slice p {} {}", run[0], run.len()))
        .collect::<Vec<_>>()
        .join(" ++ ");
    (words, state[..8].try_into().unwrap())
}

fn equality(ops: &mut &[Op], lhs: Reg, rhs: Reg) {
    let (op, rest) = ops.split_first().unwrap();
    *ops = rest;
    match op {
        Op::AssertEqF(x, y) => assert_eq!((x.idx, y.idx), (lhs.idx, rhs.idx)),
        _ => panic!("expected equality, found {op:?}"),
    }
}

#[derive(Debug, PartialEq)]
struct Tail {
    child: String,
    parent: String,
    publish: String,
}

fn trace(kind: PublicValuesOutputDigest, key: bool, imm: bool) -> Tail {
    let mut b = Builder::<InnerConfig>::new(RecursionProgramType::Shrink);
    let slots = std::array::from_fn(|_| b.uninit());
    let root = key.then(|| std::array::from_fn(|_| b.uninit()));
    tail::<_, KoalaBearPoseidon2Compress>(&mut b, slots, root, kind, imm);
    let p: &Row = slots.as_slice().borrow();
    let stream = b.into_operations().vec;
    let mut ops = stream.as_slice();
    let Some((Op::AssertEqFI(x, k), rest)) = ops.split_first() else {
        panic!("missing guard")
    };
    assert_eq!((slot(p, *x), k.as_canonical_u32()), run_guard());
    ops = rest;
    if let Some(key) = root {
        for (x, y) in key.into_iter().zip(p.vk_root) {
            equality(&mut ops, x, y);
        }
    }
    let (child, expected) = sponge(&mut ops, p);
    for (x, y) in p.digest.into_iter().zip(expected) {
        equality(&mut ops, x, y);
    }
    let (parent, output) = if matches!(ops, [Op::ImmF(..), Op::ImmF(..), ..]) {
        sponge(&mut ops, p)
    } else {
        (child.clone(), expected)
    };
    let hidden = matches!(ops, [Op::ImmF(..), ..]).then(|| zero(&mut ops).idx);
    let Some((Op::CircuitV2CommitPublicValues(q), rest)) = ops.split_first() else {
        panic!("missing commit")
    };
    assert_eq!(q.digest.map(|x| x.idx), output.map(|x| x.idx));
    let publish = commit_expr(
        &Row {
            digest: output,
            ..*p
        },
        q,
        hidden,
    );
    ops = rest;
    zero(&mut ops);
    assert!(ops.is_empty());
    Tail {
        child,
        parent,
        publish,
    }
}

fn variants(kind: impl Fn() -> PublicValuesOutputDigest) -> Tail {
    let basic = trace(kind(), false, false);
    for (key, imm) in [(false, true), (true, false), (true, true)] {
        assert_eq!(trace(kind(), key, imm), basic);
    }
    basic
}

pub(super) fn render(callers: &[(&str, (usize, String, String))]) {
    use PublicValuesOutputDigest::*;
    let modes = [
        ("reduce", variants(|| Reduce)),
        ("root", variants(|| Root)),
        ("reduceToRoot", variants(|| ReduceToRoot)),
        ("statement", variants(|| ReduceToRootStatement)),
    ];
    assert_eq!(COL.digest, std::array::from_fn(|i| 240 + i));
    assert_eq!(COL.vk_root, std::array::from_fn(|i| 198 + i));
    println!("-- SHRINK MODULE");
    println!(
        "-- Generated from the pinned Ziren builder by scripts/recursion/shrink.rs.\nmodule\n"
    );
    println!("public import Extraction.Ziren.ZkmRecursionCircuit.Callers\npublic import Spec.Ziren.Shrink\n");
    println!(
        "@[expose] public section\n\nnamespace zkm_recursion_circuit.machine\nopen Spec.Ziren"
    );
    println!("\nvariable {{F : Type}} (H : HashWords F)\n");
    println!("def callerDigest (m : Caller) (p : Row F) : Digest F :=\n  match m with");
    for (name, (_, _, expr)) in callers {
        println!("  | .{name} => H ({expr})");
    }
    for (def, child) in [("childDigest", true), ("parentDigest", false)] {
        println!("\ndef {def} (m : DigestMode) (p : Row F) : Digest F :=\n  match m with");
        for (name, t) in &modes {
            let expr = if child { &t.child } else { &t.parent };
            println!("  | .{name} => H ({expr})");
        }
    }
    println!("\ndef shrinkChecks [One F] (m : DigestMode) (key : Option (Digest F)) (p : Row F) : Prop :=");
    println!("  shrinkGuard p ∧ (∀ k, key = some k → ∀ i, k i = p ⟨198 + i.val, by omega⟩) ∧");
    println!("    ∀ i : Fin 8, p ⟨240 + i.val, by omega⟩ = childDigest H m p i");
    println!("\ndef shrinkCommit [Zero F] (m : DigestMode) (input : Row F) : Row F :=");
    println!("  let p := withDigest input (parentDigest H m input)\n  match m with");
    for (name, t) in modes {
        println!("  | .{name} => {}", t.publish);
    }
    println!("\nend zkm_recursion_circuit.machine");
    eprintln!("PASS Shrink, 16 traces across four digest modes, optional vk_root and both commit branches");
}
