//! Build the Compose and Shrink programs as the pinned prover does for a dummy
//! witness of the first pin class, and write their builder operations and the
//! instructions of the pinned compiler, one Lean term per line.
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
        ZKMCompressWithVkeyShape, ZKMCompressWitnessValues, ZKMWrapWitnessValues,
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

fn lines(path: &Path, lines: &[String]) {
    let mut file = File::create(path).unwrap();
    for line in lines {
        writeln!(file, "{line}").unwrap();
    }
}

fn emit(dir: &Path, name: &str, b: Builder<InnerConfig>, reference: RecursionProgram<F>) {
    let operations = b.into_operations();
    let mut ir = vec![];
    for op in operations.vec.iter() {
        operation(op, &mut ir);
    }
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
    emit(dir, &format!("compose{arity}"), b, reference);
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
    emit(dir, "shrink", b, reference);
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
