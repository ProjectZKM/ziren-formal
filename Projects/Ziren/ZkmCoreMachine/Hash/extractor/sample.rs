//! Print the rows of the hash chips for one program that hashes "abc" with the two SHA-256
//! syscalls and 200 bytes A3 with the Keccak sponge syscall. The pinned executor runs the
//! program and the pinned chips generate the rows.
use p3_field::PrimeField32;
use p3_matrix::Matrix;
use zkm_core_executor::{syscalls::SyscallCode, ExecutionRecord, Executor, Instruction, Opcode, Program};
use zkm_core_machine::MipsAir;
use zkm_pcs::{air::MachineAir, ZKMCoreOpts};

type F = p3_koala_bear::KoalaBear;

const W: u32 = 0x1_0000;
const H: u32 = 0x1_1000;
const INPUT: u32 = 0x1_2000;
const OUTPUT: u32 = 0x1_3000;
const INITIAL: [u32; 8] = [
    0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
];

fn store(code: &mut Vec<Instruction>, address: u32, value: u32) {
    code.push(Instruction::new(Opcode::ADD, 29, 0, value, false, true));
    code.push(Instruction::new(Opcode::ADD, 30, 0, address, false, true));
    code.push(Instruction::new(Opcode::SW, 29, 30, 0, false, true));
}

fn call(code: &mut Vec<Instruction>, syscall: SyscallCode, a: u32, b: u32) {
    code.push(Instruction::new(Opcode::ADD, 2, 0, syscall as u32, false, true));
    code.push(Instruction::new(Opcode::ADD, 4, 0, a, false, true));
    code.push(Instruction::new(Opcode::ADD, 5, 0, b, false, true));
    code.push(Instruction::new(Opcode::SYSCALL, 2, 4, 5, false, false));
}

fn main() {
    let mut code = vec![];
    let mut block = [0u32; 16];
    block[0] = 0x61626380;
    block[15] = 0x18;
    for (i, word) in block.into_iter().enumerate() {
        store(&mut code, W + 4 * i as u32, word);
    }
    for (i, word) in INITIAL.into_iter().enumerate() {
        store(&mut code, H + 4 * i as u32, word);
    }
    let mut message = vec![0xa3u8; 200];
    message.push(0x06);
    message.resize(287, 0);
    message.push(0x80);
    for (i, bytes) in message.chunks(4).enumerate() {
        store(&mut code, INPUT + 4 * i as u32, u32::from_le_bytes(bytes.try_into().unwrap()));
    }
    store(&mut code, OUTPUT + 64, 72);
    call(&mut code, SyscallCode::SHA_EXTEND, W, 0);
    call(&mut code, SyscallCode::SHA_COMPRESS, W, H);
    call(&mut code, SyscallCode::KECCAK_SPONGE, INPUT, OUTPUT);
    let mut runtime = Executor::new(Program::new(code, 0, 0), ZKMCoreOpts::default());
    runtime.run().unwrap();
    assert_eq!(runtime.records.len(), 1);
    let record = &runtime.records[0];
    let chips = MipsAir::<F>::chips();
    for (name, rows) in [
        ("ShaExtend", 48),
        ("ShaExtendControl", 1),
        ("ShaCompress", 80),
        ("ShaCompressControl", 1),
        ("KeccakSponge", 12),
        ("KeccakSpongeControl", 2),
    ] {
        let chip = chips.iter().find(|c| c.name() == name).unwrap();
        let trace = chip.generate_trace(record, &mut ExecutionRecord::default()).unwrap();
        println!("-- ROWS {name}");
        for row in trace.rows().take(rows) {
            // Column `i` is the 32-bit digit `i`.
            let mut digits: Vec<_> = row.into_iter().map(|x| format!("{:08x}", x.as_canonical_u32())).collect();
            digits.reverse();
            println!("0x{}", digits.concat());
        }
    }
    eprintln!("PASS the pinned executor and chips generated the sample rows");
}
