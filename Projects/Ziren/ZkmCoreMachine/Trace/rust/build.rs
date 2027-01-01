mod parser;

use parser::{Air, P};
use std::{env, fmt::Write, fs, path::PathBuf};

// Opcode subset of Lookup/Extraction.lean exercised by the registered chips.
// In particular, ShrCarry takes c modulo 8 and Range admits widths 0..=10.
// This Boolean expression uses only operators common to Rust and CUDA C++.
const BYTE: &str = r#"mult == 0 ||
    (b < 256 && c < 256 && (
        (op == 0 && a == (b & c) && hi == 0) ||
        (op == 2 && a == (b ^ c) && hi == 0) ||
        (op == 4 && a == 0 && hi == 0) ||
        (op == 5 && a == (b >> (c & 7)) && hi == (b & ((1 << (c & 7)) - 1))) ||
        (op == 6 && ((a == 1 && b < c) || (a == 0 && b >= c)) && hi == 0) ||
        (op == 8 && a < 65536 && hi == 0 && b == 0 && c == 0) ||
        (op == 10 && hi == 0 && c == 0 && b <= 10 && a < (1 << b))
    ))"#;

fn prelude(cuda: bool) -> String {
    if cuda {
        format!(
            r#"#pragma once
#include <stdint.h>
static __device__ __forceinline__ uint32_t zf_air_add(uint32_t a, uint32_t b) {{
    uint32_t s = a + b;
    return s >= {P}u ? s - {P}u : s;
}}
static __device__ __forceinline__ uint32_t zf_air_sub(uint32_t a, uint32_t b) {{
    return a >= b ? a - b : a + {P}u - b;
}}
static __device__ __forceinline__ uint32_t zf_air_mul(uint32_t a, uint32_t b) {{
    return (uint64_t)a * b % {P}u;
}}
static __device__ __forceinline__ uint32_t zf_air_byte(uint32_t mult, uint32_t op, uint32_t a, uint32_t hi, uint32_t b, uint32_t c) {{
    return {BYTE};
}}
"#
        )
    } else {
        format!(
            r#"pub const MODULUS: u32 = {P};
#[inline]
fn zf_air_add(a:u32,b:u32) -> u32 {{
    let s = a+b;
    if s >= MODULUS {{ s - MODULUS }} else {{ s }}
}}
#[inline]
fn zf_air_sub(a:u32,b:u32) -> u32 {{
    if a >= b {{ a - b }} else {{ a + MODULUS - b }}
}}
#[inline]
fn zf_air_mul(a:u32,b:u32) -> u32 {{
    (a as u64 * b as u64 % MODULUS as u64) as u32
}}
#[inline]
fn zf_air_byte(mult:u32, op:u32, a:u32, hi:u32, b:u32, c:u32) -> u32 {{
    u32::from({BYTE})
}}
"#
        )
    }
}

fn emit(name: &str, air: &Air, cuda: bool, output: &mut String) {
    let sends = air.lookups.iter().filter(|l| l.send).count();
    let receives = air.lookups.len() - sends;
    let bytes = air.lookups.iter().filter(|l| l.kind == "Byte").count();
    let width = air.width;
    let constraints = air.constraints;
    let verdict = air.values.len() + bytes;
    let output_width = verdict + 1;
    assert_eq!(
        (sends, receives, bytes, output_width),
        match name {
            "sha_extend" => (78, 6, 72, 675),
            "sha_compress" => (119, 2, 116, 1391),
            "jump" => (19, 4, 14, 216),
            "memory_bump" => (9, 1, 8, 78),
            _ => unreachable!(),
        },
        "review changed AIR layout"
    );
    if cuda {
        writeln!(
            output,
            "static __device__ __forceinline__ void {name}(const uint32_t* m, uint32_t* out) {{"
        )
        .unwrap();
    } else {
        let id = name.to_ascii_uppercase();
        writeln!(output, "const {id}_LAYOUT: Layout = Layout {{ width: {width}, constraints: {constraints}, sends: {sends}, receives: {receives}, byte_checks: {bytes}, output_width: {output_width} }};").unwrap();
        writeln!(output, "const {id}_MESSAGES: &[Message] = &[").unwrap();
        for l in &air.lookups {
            writeln!(
                output,
                "Message {{send: {}, kind: Kind::{}, offset: {}, arity: {}}},",
                l.send, l.kind, l.offset, l.arity
            )
            .unwrap();
        }
        writeln!(output, "];\nfn {name}(m: &[u32], out: &mut [u32]) {{").unwrap();
        writeln!(
            output,
            "    let m: &[u32; {width}] = m.try_into().unwrap();"
        )
        .unwrap();
        writeln!(
            output,
            "    let out: &mut [u32; {output_width}] = out.try_into().unwrap();"
        )
        .unwrap();
    }
    let binding = if cuda { "const uint32_t" } else { "let" };
    for (index, expr) in air.bindings.iter().enumerate() {
        writeln!(output, "    {binding} t{index} = {expr};").unwrap();
    }
    writeln!(
        output,
        "    {} valid = true;",
        if cuda { "bool" } else { "let mut" }
    )
    .unwrap();
    for (index, expr) in air.values.iter().enumerate() {
        writeln!(output, "    out[{index}] = {expr};").unwrap();
        if index < constraints {
            writeln!(output, "    valid &= out[{index}] == 0;").unwrap();
        }
    }
    let mut bit = air.values.len();
    for l in air.lookups.iter().filter(|l| l.send) {
        let i = l.offset;
        if l.kind == "Byte" {
            let args = (i..=i + 5)
                .map(|j| format!("out[{j}]"))
                .collect::<Vec<_>>()
                .join(", ");
            writeln!(
                output,
                "    out[{bit}] = zf_air_byte({args});\n    valid &= out[{bit}] != 0;"
            )
            .unwrap();
            bit += 1;
        } else if l.kind == "Memory" {
            // Trace/compare.py bounds local read ports after field gating.
            for j in i + 4..=i + 7 {
                writeln!(output, "    valid &= zf_air_mul(out[{i}], out[{j}]) < 256;").unwrap();
            }
        }
    }
    assert_eq!(bit, verdict);
    let result = if cuda { "valid" } else { "u32::from(valid)" };
    writeln!(output, "    out[{verdict}] = {result};\n}}").unwrap();
}

mod lookup_build;

fn main() {
    println!("cargo:rerun-if-changed=lookup_build.rs");
    println!("cargo:rerun-if-changed=build.rs");
    println!("cargo:rerun-if-changed=parser.rs");
    let out = PathBuf::from(env::var_os("OUT_DIR").unwrap());
    let mut rust = prelude(false);
    let mut cuda = prelude(true);
    for (chip, name) in [
        ("ShaExtend", "sha_extend"),
        ("ShaCompress", "sha_compress"),
        ("Jump", "jump"),
        ("MemoryBump", "memory_bump"),
    ] {
        let file = if chip.starts_with("Sha") {
            format!("../../Hash/Generated/{chip}.lean")
        } else {
            format!("../extractor/{chip}.air")
        };
        println!("cargo:rerun-if-changed={file}");
        let air = parser::parse(chip, &fs::read_to_string(file).unwrap());
        emit(name, &air, false, &mut rust);
        emit(name, &air, true, &mut cuda);
    }
    lookup_build::emit(false, &mut rust);
    lookup_build::emit(true, &mut cuda);
    fs::write(out.join("air.rs"), rust).unwrap();
    fs::write(out.join("air.cuh"), cuda).unwrap();
    #[cfg(feature = "cuda")]
    cuda_build::compile(&out);
}

#[cfg(feature = "cuda")]
mod cuda_build;
