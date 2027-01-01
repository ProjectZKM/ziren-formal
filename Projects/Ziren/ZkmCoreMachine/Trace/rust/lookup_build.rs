//! Emit one set of lookup predicates with Rust and CUDA wrappers.
//! All words are canonical u32. Every variable shift is range checked.
use std::fmt::Write;

const PREDICATES: &[(&str, &str)] = &[
    (
        "byte",
        r#"tag <= 9 && b < 256 && c < 256 && (
    (tag == 0 && a == (b & c) && hi == 0) ||
    (tag == 1 && a == (b | c) && hi == 0) ||
    (tag == 2 && a == (b ^ c) && hi == 0) ||
    (tag == 3 && a == ((b << (c & 7)) & 255) && hi == 0) ||
    (tag == 4 && a == 0 && hi == 0) ||
    (tag == 5 && a == (b >> (c & 7)) && hi == (b & ((1 << (c & 7)) - 1))) ||
    (tag == 6 && a <= 1 && (a == 1) == (b < c) && hi == 0) ||
    (tag == 7 && a == (b >> 7) && hi == 0 && c == 0) ||
    (tag == 8 && a < 65536 && hi == 0 && b == 0 && c == 0) ||
    (tag == 9 && a == (255 ^ (b | c)) && hi == 0))"#,
    ),
    (
        "range",
        "tag == 10 && hi == 0 && c == 0 && b <= 10 && a < (1 << b)",
    ),
    ("member", "byte || range"),
    (
        "location",
        r#"(byte && table == 0 && slot < 65536 && (
      (tag == 7 && b == (slot >> 8)) ||
      (tag == 8 && a == slot) ||
      (tag != 7 && tag != 8 && slot == ((b << 8) + c)))) ||
    (range && table == 1 && (slot == (1 << b) + a || (slot == 0 && b == 0 && a == 0)))"#,
    ),
    ("balanced", "sent > 0 && sent == received"),
    ("valid", "location && balanced"),
];

pub fn emit(cuda: bool, output: &mut String) {
    let signature = if cuda {
        "static __device__ __forceinline__ void lookup(const uint32_t *m, uint32_t *out)"
    } else {
        "fn lookup(m: &[u32], out: &mut [u32])"
    };
    writeln!(output, "{signature} {{").unwrap();
    let number = if cuda { "uint32_t" } else { "let" };
    for (i, name) in [
        "tag", "a", "hi", "b", "c", "table", "slot", "sent", "received",
    ]
    .iter()
    .enumerate()
    {
        writeln!(output, "  {number} {name} = m[{i}];").unwrap();
    }
    let boolean = if cuda { "bool" } else { "let" };
    for (name, expression) in PREDICATES {
        writeln!(output, "  {boolean} {name} = {expression};").unwrap();
    }
    for (i, flag) in ["member", "location", "balanced", "valid"]
        .iter()
        .enumerate()
    {
        let expr = if cuda {
            flag.to_string()
        } else {
            format!("u32::from({flag})")
        };
        writeln!(output, "  out[{i}] = {expr};").unwrap();
    }
    writeln!(output, "}}").unwrap();
}
