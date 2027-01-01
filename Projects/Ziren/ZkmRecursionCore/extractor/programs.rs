//! Build the Compose and Shrink programs as the pinned prover does for a dummy
//! witness of the first pin class, and write their builder operations and the
//! instructions of the pinned compiler, one Lean term per line. The ranges of
//! named components are written beside them.
//! Built as a binary in a temporary copy of zkm-recursion-circuit.
use std::{fs::File, io::Write, path::Path};

use zkm_pcs::{
    koala_bear_poseidon2::{KoalaBearPoseidon2, KoalaBearPoseidon2Compress},
    shape::OrderedShape,
};
use zkm_primitives::types::RecursionProgramType;
use zkm_recursion_compiler::{
    circuit::AsmCompiler,
    config::InnerConfig,
    ir::{Builder, DslIr},
};
use zkm_recursion_circuit::{
    machine::{
        programs::{build_compose_program, build_wrap_program},
        verify_compress_jagged, verify_wrap_jagged, PublicValuesOutputDigest,
        ZKMCompressWithVkeyShape, ZKMCompressWitnessValues, ZKMMerkleProofVerifier,
        ZKMWrapWitnessValues,
    },
    witness::Witnessable,
};
use zkm_recursion_core::{
    machine::RecursionAir, shape::RecursionShapeConfig, RecursionProgram, VK_MERKLE_TREE_HEIGHT,
};

mod print;
use print::*;

/// `CompressAir` of the prover.
type Air = RecursionAir<F, 3>;

/// The first enumerated tuple of child shapes, as `ZKMProofShape::generate` orders it.
fn shape(arity: usize) -> ZKMCompressWithVkeyShape {
    let config = RecursionShapeConfig::<F, Air>::default();
    let mut shapes: Vec<OrderedShape> = config.get_all_shape_combinations(arity).next().unwrap();
    for s in shapes.iter_mut() {
        s.inner.sort();
    }
    ZKMCompressWithVkeyShape {
        compress_shape: shapes.into(),
        merkle_tree_height: VK_MERKLE_TREE_HEIGHT,
    }
}

/// Parallel blocks in the order of their first operation: depth, index of the
/// first operation in the flat list, and the length of each block.
fn blocks(ops: &[Op], depth: usize, at: &mut usize, out: &mut Vec<String>) {
    for op in ops {
        if let DslIr::Parallel(inner) = op {
            let slot = out.len();
            out.push(String::new());
            let start = *at;
            let mut lengths = vec![];
            for block in inner {
                let before = *at;
                blocks(&block.ops.vec, depth + 1, at, out);
                lengths.push((*at - before).to_string());
            }
            out[slot] = format!("{depth} {start} {}", lengths.join(" "));
        } else {
            *at += 1;
        }
    }
}

/// The number of operations in the flat list.
fn count(ops: &[Op]) -> usize {
    ops.iter()
        .map(|op| match op {
            DslIr::Parallel(inner) => inner.iter().map(|block| count(&block.ops.vec)).sum(),
            _ => 1,
        })
        .sum()
}

/// A named range of the flat list: first operation, end, name.
type Mark = (usize, usize, String);

/// The regions that the pinned code brackets with `cycle_tracker_v2_enter` and
/// `cycle_tracker_v2_exit`, markers included.
fn regions(ops: &[Op], at: &mut usize, open: &mut Vec<(String, usize)>, out: &mut Vec<Mark>) {
    for op in ops {
        match op {
            DslIr::Parallel(inner) => {
                for block in inner {
                    regions(&block.ops.vec, at, open, out);
                }
            }
            DslIr::CycleTrackerV2Enter(name) => {
                open.push((name.replace(' ', "_"), *at));
                *at += 1;
            }
            DslIr::CycleTrackerV2Exit => {
                let (name, start) = open.pop().expect("an exit without a region");
                *at += 1;
                out.push((start, *at, name));
            }
            _ => *at += 1,
        }
    }
}

/// The start of a program, built again with the three statements that open
/// `verify_compress_jagged` and `verify_wrap_jagged`: the witness is read, the
/// verifying keys are hashed and their membership in the allow-list is checked.
/// Returns the operations and the range of each statement. `emit` requires the
/// operations to be the start of the program.
macro_rules! head {
    ($kind:expr, $input:expr, $config:ty) => {{
        let mut b = Builder::<InnerConfig>::new($kind);
        let variable = $input.read(&mut b);
        let read = count(&b.get_mut_operations().vec);
        let hashes: Vec<_> = variable.vks_and_proofs.iter().map(|(vk, _)| vk.hash(&mut b)).collect();
        let hashed = count(&b.get_mut_operations().vec);
        ZKMMerkleProofVerifier::<InnerConfig, $config>::verify(
            &mut b,
            hashes,
            variable.vk_merkle_data,
            true,
        );
        let verified = count(&b.get_mut_operations().vec);
        let mut ir = vec![];
        for op in b.into_operations().vec.iter() {
            operation(op, &mut ir);
        }
        let marks: Vec<Mark> = vec![
            (0, read, "witness".to_string()),
            (read, hashed, "vk_hash".to_string()),
            (hashed, verified, "vk_merkle".to_string()),
        ];
        (ir, marks)
    }};
}

fn lines(path: &Path, lines: &[String]) {
    let mut file = File::create(path).unwrap();
    for line in lines {
        writeln!(file, "{line}").unwrap();
    }
}

fn emit(
    dir: &Path,
    name: &str,
    b: Builder<InnerConfig>,
    reference: RecursionProgram<F>,
    head: (Vec<String>, Vec<Mark>),
) {
    let operations = b.into_operations();
    let mut ir = vec![];
    for op in operations.vec.iter() {
        operation(op, &mut ir);
    }
    let (start, mut marks) = head;
    assert!(ir.len() >= start.len() && ir[..start.len()] == start[..], "{name} starts otherwise");
    let (mut at, mut open) = (0, vec![]);
    regions(&operations.vec, &mut at, &mut open, &mut marks);
    assert!(at == ir.len() && open.is_empty(), "{name} leaves a region open");
    marks.sort();
    let marks: Vec<String> =
        marks.iter().map(|(start, end, name)| format!("{start} {end} {name}")).collect();
    let mut tree = vec![];
    let mut at = 0;
    blocks(&operations.vec, 0, &mut at, &mut tree);
    assert_eq!(at, ir.len());
    let compiled = AsmCompiler::<InnerConfig>::default().compile(operations);
    let mut ops = vec![];
    for i in compiled.iter_instructions() {
        instruction(i, &mut ops);
    }
    // The constructor of the pinned prover returns the same instructions.
    let mut expected = vec![];
    for i in reference.iter_instructions() {
        instruction(i, &mut expected);
    }
    assert!(ops == expected, "{name} differs from the program of its constructor");
    lines(&dir.join(format!("{name}.ir")), &ir);
    lines(&dir.join(format!("{name}.ops")), &ops);
    lines(&dir.join(format!("{name}.blocks")), &tree);
    lines(&dir.join(format!("{name}.marks")), &marks);
    eprintln!(
        "PASS {name}: {} operations in {} parallel blocks, {} instructions",
        ir.len(),
        tree.len(),
        ops.len()
    );
}

fn compose(dir: &Path, arity: usize) {
    let machine = Air::compress_machine(KoalaBearPoseidon2::default());
    let input = ZKMCompressWitnessValues::dummy::<Air>(&machine, &shape(arity));
    let rows = machine.max_log_row_count();
    let kind = || PublicValuesOutputDigest::Reduce;
    let mut b = Builder::<InnerConfig>::new(RecursionProgramType::Compress);
    let variable = input.read(&mut b);
    verify_compress_jagged::<InnerConfig, KoalaBearPoseidon2, Air>(
        &mut b, variable, &machine, true, kind(), rows,
    );
    let reference = build_compose_program(&machine, &input, rows, true, kind());
    let head = head!(RecursionProgramType::Compress, input, KoalaBearPoseidon2);
    emit(dir, &format!("compose{arity}"), b, reference, head);
}

fn shrink(dir: &Path) {
    let machine = Air::compress_machine(KoalaBearPoseidon2Compress::default());
    let input = ZKMWrapWitnessValues::dummy::<Air>(&machine, &shape(1));
    let rows = machine.max_log_row_count();
    let mut b = Builder::<InnerConfig>::new(RecursionProgramType::Shrink);
    let variable = input.read(&mut b);
    verify_wrap_jagged::<InnerConfig, KoalaBearPoseidon2Compress, Air>(
        &mut b,
        variable,
        &machine,
        true,
        rows,
        PublicValuesOutputDigest::Reduce,
    );
    let reference = build_wrap_program(&machine, &input, rows, true);
    let head = head!(RecursionProgramType::Shrink, input, KoalaBearPoseidon2Compress);
    emit(dir, "shrink", b, reference, head);
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let dir = Path::new(&args[1]);
    for name in &args[2..] {
        match name.as_str() {
            "shrink" => shrink(dir),
            "compose1" => compose(dir, 1),
            "compose2" => compose(dir, 2),
            "compose3" => compose(dir, 3),
            _ => panic!("unknown program {name}"),
        }
    }
}
