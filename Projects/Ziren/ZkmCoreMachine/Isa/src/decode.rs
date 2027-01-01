//! Decode instruction words with the executor's own decoder, one line per word.
use zkm_core_executor::Instruction;

fn main() {
    let path = std::env::args().nth(1).expect("file of hexadecimal words");
    for line in std::fs::read_to_string(path).unwrap().lines() {
        let word = u32::from_str_radix(line, 16).unwrap();
        match Instruction::decode_from(word) {
            Ok(i) => println!(
                "{word:08x} {} {:?} {} {} {} {} {}",
                i.opcode as u32, i.opcode, i.op_a, i.op_b, i.op_c, i.imm_b, i.imm_c
            ),
            Err(e) => println!("{word:08x} error {e}"),
        }
    }
}
