//! Run the pinned `translate` on the pinned circuit builder, with stand-ins for
//! the gadgets that are recorded elsewhere, and print a fingerprint of the
//! emitted circuit for a list of tapes.
#![allow(dead_code, unused, clippy::all)]

pub trait CircuitTrait {
    fn fresh_one(&mut self) -> usize;
    fn zero(&mut self) -> usize;
    fn one(&mut self) -> usize;
    fn xor_wire(&mut self, x: usize, y: usize) -> usize;
    fn or_wire(&mut self, x: usize, y: usize) -> usize;
    fn and_wire(&mut self, x: usize, y: usize) -> usize;
    fn gate_counts(&self) -> GateCounts;
    /// Emit a row without simplification.
    fn raw(&mut self, op: usize, x: usize, y: usize) -> usize;
}

pub trait ValuedBuilder: CircuitTrait {
    fn set_input(&mut self, wire: usize, value: bool);
}

pub trait Probe {
    fn probe(&self, wire: usize) -> bool;
}

pub struct GateCounts {
    pub direct_and: usize,
    pub direct_or: usize,
}

/// A stand-in emits one row per argument wire and one per result wire.
fn call<T: CircuitTrait>(b: &mut T, tag: usize, args: &[usize], n: usize) -> Vec<usize> {
    for &x in args {
        b.raw(0, x, tag);
    }
    (0..n).map(|i| b.raw(1, tag, i)).collect()
}

/// With `--cfg full` the original gadgets replace the stand-ins.
#[cfg(full)]
mod koala {
    use super::CircuitTrait;
    include!("koala_full.rs");
}
#[cfg(full)]
mod tower {
    use super::CircuitTrait;
    include!("tower_full.rs");
}
#[cfg(full)]
mod blake3 {
    use super::CircuitTrait;
    include!("blake3_full.rs");
}

#[cfg(not(full))]
mod koala {
    use super::{call, CircuitTrait};
    include!("koala_part.rs");
    pub fn add<T: CircuitTrait>(b: &mut T, x: &Fp, y: &Fp) -> Fp {
        call(b, 3, &[&x[..], &y[..]].concat(), BITS)
    }
    pub fn sub<T: CircuitTrait>(b: &mut T, x: &Fp, y: &Fp) -> Fp {
        call(b, 4, &[&x[..], &y[..]].concat(), BITS)
    }
    pub fn mul<T: CircuitTrait>(b: &mut T, x: &Fp, y: &Fp) -> Fp {
        call(b, 5, &[&x[..], &y[..]].concat(), BITS)
    }
    pub fn is_canonical<T: CircuitTrait>(b: &mut T, x: &[usize]) -> usize {
        call(b, 6, x, 1)[0]
    }
}

#[cfg(not(full))]
mod tower {
    use super::{call, CircuitTrait};
    include!("tower_part.rs");
    pub fn mul<T: CircuitTrait>(b: &mut T, x: &[usize], y: &[usize]) -> Vec<usize> {
        call(b, 1, &[x, y].concat(), 128)
    }
    pub fn square<T: CircuitTrait>(b: &mut T, x: &[usize]) -> Vec<usize> {
        call(b, 2, x, 128)
    }
}

#[cfg(not(full))]
mod blake3 {
    use super::{call, CircuitTrait};
    include!("blake3_part.rs");
    fn number(w: &U32) -> usize {
        assert!(w.iter().all(|&x| x < 2), "a parameter is not constant");
        w.iter().enumerate().fold(0, |a, (i, &x)| a | x << i)
    }
    fn compress<T: CircuitTrait>(
        b: &mut T, chaining_value: &[U32; 8], block_words: &[U32; 16], counter: u64, block_len: U32, flags: U32,
    ) -> [U32; 16] {
        for n in [counter as usize, number(&block_len), number(&flags)] {
            b.raw(2, n, 7);
        }
        let out = call(b, 7, &[chaining_value.concat(), block_words.concat()].concat(), 512);
        core::array::from_fn(|i| out[32 * i..32 * i + 32].try_into().unwrap())
    }
}

mod translator {
    use super::koala::{self, mux_words};
    use super::{blake3, tower, CircuitTrait, Probe, ValuedBuilder};
    include!("translator.rs");
}
use translator::{translate, BTape, KbOp, Opd, Options, TOp};

mod upstream {
    #[derive(Debug, Clone)]
    pub enum GateOperation {
        Base(Operation<bool>),
    }
    include!("operation.rs");
    pub struct CircuitAdapter {
        pub next_wire: usize,
        pub zero: Option<usize>,
        pub one: Option<usize>,
        pub gates: Vec<GateOperation>,
    }
    pub trait CircuitTrait {
        fn zero(&mut self) -> usize;
        fn one(&mut self) -> usize;
        fn xor_wire(&mut self, x: usize, y: usize) -> usize;
        fn or_wire(&mut self, x: usize, y: usize) -> usize;
        fn and_wire(&mut self, x: usize, y: usize) -> usize;
    }
    mod part {
        use super::super::upstream as own;
        use own::{CircuitAdapter, GateOperation, Operation};
        include!("adapter.rs");
    }
}
use upstream::{CircuitAdapter, CircuitTrait as Inner, GateOperation, Operation};

/// The upstream builder with the row of every wire it creates.
struct Host {
    inner: CircuitAdapter,
    rows: Vec<u128>,
}

impl Host {
    fn log(&mut self) {
        for GateOperation::Base(op) in std::mem::take(&mut self.inner.gates) {
            let (k, d, x, y) = match op {
                Operation::Add(d, x, y) => (0, d, x, y),
                Operation::Or(d, x, y) => (1, d, x, y),
                Operation::Mul(d, x, y) => (2, d, x, y),
                Operation::Const(..) => panic!("unexpected constant gate"),
            };
            assert_eq!(d, self.rows.len() + 2, "wires are not numbered in order");
            self.rows.push(k + 4 * x as u128 + ((y as u128) << 32));
        }
    }
}

impl CircuitTrait for Host {
    fn fresh_one(&mut self) -> usize {
        self.inner.next_wire += 1;
        self.inner.next_wire - 1
    }
    fn zero(&mut self) -> usize {
        self.inner.zero()
    }
    fn one(&mut self) -> usize {
        self.inner.one()
    }
    fn xor_wire(&mut self, x: usize, y: usize) -> usize {
        let w = self.inner.xor_wire(x, y);
        self.log();
        w
    }
    fn or_wire(&mut self, x: usize, y: usize) -> usize {
        let w = self.inner.or_wire(x, y);
        self.log();
        w
    }
    fn and_wire(&mut self, x: usize, y: usize) -> usize {
        let w = self.inner.and_wire(x, y);
        self.log();
        w
    }
    fn gate_counts(&self) -> GateCounts {
        GateCounts { direct_and: 0, direct_or: 0 }
    }
    fn raw(&mut self, op: usize, x: usize, y: usize) -> usize {
        let w = self.fresh_one();
        assert_eq!(w, self.rows.len() + 2);
        self.rows.push(op as u128 + 4 * x as u128 + ((y as u128) << 32));
        w
    }
}

impl ValuedBuilder for Host {
    fn set_input(&mut self, wire: usize, value: bool) {
        assert_eq!(wire, self.rows.len() + 2, "an input wire is set late");
        self.rows.push(3 + 4 * value as u128);
    }
}

impl Probe for Host {
    fn probe(&self, _: usize) -> bool {
        false
    }
}

fn opd(o: &Opd) -> String {
    match o {
        Opd::Var(v) => format!("(.var {v})"),
        Opd::Const(c) => format!("(.const {c:#x})"),
    }
}

fn show(op: &TOp) -> String {
    let list = |v: &[Opd]| {
        format!("[{}]", v.iter().map(|o| opd(o)[1..].trim_end_matches(')').to_string()).collect::<Vec<_>>().join(", "))
    };
    match op {
        TOp::Input(n) => format!(".input {n}"),
        TOp::Add(x, y) => format!(".add {} {}", opd(x), opd(y)),
        TOp::Mul(x, y) => format!(".mul {} {}", opd(x), opd(y)),
        TOp::Inv(x) => format!(".inv {}", opd(x)),
        TOp::AssertEq(x, y) => format!(".assertEq {} {}", opd(x), opd(y)),
        TOp::AssertNonZero(x) => format!(".assertNonZero {}", opd(x)),
        TOp::ToBytes(x) => format!(".toBytes {}", opd(x)),
        TOp::FromBytes(v) => format!(".fromBytes {}", list(v)),
        TOp::ByteBits(x) => format!(".byteBits {}", opd(x)),
        TOp::Blake3(v) => format!(".blake3 {}", list(v)),
        TOp::Transpose(v) => format!(".transpose {}", list(v)),
        TOp::Select(s, x, y) => format!(".select {} {} {}", opd(s), opd(x), opd(y)),
        TOp::Blake3Slots { slots, len } => format!(".blake3Slots {} {len}", list(slots)),
        TOp::MerkleNode { bit, cur, sib } => format!(
            ".merkleNode {} {} {} {} {}", opd(bit), opd(&cur[0]), opd(&cur[1]), opd(&sib[0]), opd(&sib[1])
        ),
        TOp::Square(x) => format!(".square {}", opd(x)),
        TOp::Kb(k, x, y) => format!(".kb .{k:?} {} {}", opd(x), opd(y)),
    }
}

fn run(name: &str, ops: Vec<TOp>, inputs: Vec<u128>) {
    for op in &ops {
        println!("{}", show(op));
    }
    let limit = None;
    // The recorded inputs only feed the width assertions, which zeros satisfy.
    let tape = BTape { ops, inputs: vec![0; inputs.len()], values: vec![] };
    let inner = CircuitAdapter { next_wire: 2, zero: Some(0), one: Some(1), gates: vec![] };
    let mut b = Host { inner, rows: vec![] };
    let report = translate(&mut b, &tape, &inputs, Options { check_values: false, limit });
    assert_eq!(b.rows.len() + 2, b.inner.next_wire, "a wire has no row");
    const P: u128 = (1 << 61) - 1;
    let (mut x, mut y) = (0u128, 0u128);
    for row in &b.rows {
        x = (x * 1_000_003 + row + 1) % P;
        y = (y * 998_244_353 + row + 1) % P;
    }
    let inputs = inputs.iter().map(u128::to_string).collect::<Vec<_>>().join(" ");
    println!("Inputs {inputs}");
    println!("Case {name} {} {x} {y} {}", b.rows.len(), report.output);
}

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0 >> 11
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
    fn wide(&mut self) -> u128 {
        (self.next() as u128) << 80 ^ (self.next() as u128) << 40 ^ self.next() as u128
    }
}

/// A tape that meets the limits of the translator. Hashes stay short.
fn random(r: &mut Rng, size: usize) -> (Vec<TOp>, Vec<u128>) {
    let (mut ops, mut n, mut inputs) = (vec![], 0u32, vec![]);
    while ops.len() < size {
        let small = r.below(3) == 0;
        let mut o = |r: &mut Rng, limit: u128| -> Opd {
            if n == 0 || r.below(5) == 0 {
                Opd::Const(r.wide() % limit)
            } else {
                // Prefer recent variables, so that results are read.
                let back = if r.below(2) == 0 { r.below(n.min(4) as usize) } else { r.below(n as usize) };
                Opd::Var(n - 1 - back as u32)
            }
        };
        let big = u128::MAX;
        let op = match r.below(if ops.len() < 3 { 3 } else { 40 }) {
            0..=6 => {
                inputs.push(if small { r.below(256) as u128 } else { r.wide() });
                let k = if r.below(12) == 0 { r.below(inputs.len()) } else { inputs.len() - 1 };
                TOp::Input(k as u64)
            }
            7..=9 => TOp::Add(o(r, big), o(r, big)),
            10 => TOp::Mul(o(r, big), o(r, big)),
            11 => TOp::Square(o(r, big)),
            12 if r.below(8) == 0 => TOp::Inv(o(r, big)),
            12..=15 => TOp::AssertEq(o(r, 300), o(r, 300)),
            16 => TOp::AssertNonZero(o(r, big)),
            17..=18 => TOp::ToBytes(o(r, big)),
            19..=21 => TOp::FromBytes((0..r.below(17)).map(|_| o(r, 256)).collect()),
            22..=23 => TOp::ByteBits(o(r, 256)),
            24 => TOp::Blake3((0..r.below(6)).map(|_| o(r, 256)).collect()),
            25 => TOp::Transpose((0..r.below(6)).map(|_| o(r, big)).collect()),
            26..=31 => TOp::Select(o(r, 2), o(r, 256), o(r, 256)),
            32 => {
                let slots: Vec<Opd> = (0..r.below(4)).map(|_| o(r, big)).collect();
                let len = r.below(16 * slots.len() + 1);
                TOp::Blake3Slots { slots, len }
            }
            33 => TOp::MerkleNode { bit: o(r, 2), cur: [o(r, big), o(r, big)], sib: [o(r, big), o(r, big)] },
            _ => {
                let k = [KbOp::Add, KbOp::Sub, KbOp::Mul][r.below(3)];
                TOp::Kb(k, o(r, translator::KB_PRIME), o(r, translator::KB_PRIME))
            }
        };
        n += op.defines() as u32;
        ops.push(op);
    }
    (ops, inputs)
}

/// One small tape for every operation, operand source and inference rule.
fn chosen() -> Vec<(&'static str, Vec<TOp>, Vec<u128>)> {
    use Opd::{Const as C, Var as V};
    let wide = 0x0123_4567_89ab_cdef_0011_2233_4455_6677u128;
    let two = vec![wide, !wide];
    let i = |n| TOp::Input(n);
    vec![
        ("empty", vec![], vec![]),
        ("addition", vec![i(0), i(1), TOp::Add(V(0), V(1)), TOp::Add(V(2), C(5)), TOp::Add(V(3), V(3)),
            TOp::AssertEq(V(3), V(4))], two.clone()),
        ("product", vec![i(0), i(1), TOp::Mul(V(0), V(1)), TOp::Square(V(2)), TOp::Mul(V(3), C(7)),
            TOp::AssertNonZero(V(4))], two.clone()),
        ("inverse", vec![i(0), TOp::Inv(V(0))], vec![wide]),
        ("nonzero", vec![i(0), TOp::AssertNonZero(V(0)), TOp::AssertNonZero(C(9)), TOp::AssertNonZero(C(0))],
            vec![wide]),
        ("equality", vec![i(0), TOp::AssertEq(V(0), C(200)), i(1), TOp::AssertEq(V(1), C(300)),
            TOp::AssertEq(C(3), C(3)), TOp::AssertEq(C(3), C(4))], vec![200, 300]),
        ("bytes", vec![i(0), TOp::ToBytes(V(0)), TOp::FromBytes((1..17).map(V).collect()),
            TOp::AssertEq(V(17), V(0)), TOp::FromBytes(vec![V(3), C(255), V(0)])], vec![wide]),
        ("byte inputs", vec![i(0), i(1), TOp::FromBytes(vec![V(0), V(1), C(1)]), TOp::AssertNonZero(V(2))],
            vec![17, 255]),
        ("bits", vec![i(0), TOp::ByteBits(V(0)), TOp::Select(V(3), V(1), C(1)), TOp::AssertNonZero(V(9)),
            i(1), TOp::Add(V(10), C(1)), TOp::ByteBits(V(11))], vec![0xa5, 3]),
        ("byte hash", vec![i(0), i(1), i(2), TOp::Select(V(2), V(0), V(1)), TOp::Blake3(vec![V(3), C(7), V(0)]),
            TOp::AssertEq(V(4), C(12))], vec![1, 2, 1]),
        ("empty hash", vec![TOp::Blake3(vec![]), TOp::AssertNonZero(V(31))], vec![]),
        ("transpose", vec![i(0), i(1), TOp::Transpose(vec![V(0), C(6), V(1)]), TOp::AssertNonZero(V(2)),
            TOp::AssertEq(V(3), V(129))], two.clone()),
        ("selection", vec![i(0), i(1), i(2), TOp::Select(V(2), V(0), V(1)), TOp::AssertNonZero(V(3)),
            TOp::Add(V(0), V(1)), TOp::Select(V(4), V(0), V(1)), TOp::Select(C(1), V(0), V(1)),
            TOp::Select(C(2), V(0), V(1))], vec![wide, 5, 1]),
        ("slot hash", vec![i(0), i(1), TOp::Blake3Slots { slots: vec![V(0), V(1)], len: 20 },
            TOp::AssertEq(V(2), V(3))], vec![wide, 99]),
        ("constant slots", vec![i(0), TOp::Blake3Slots { slots: vec![V(0), C(1), C(0)], len: 17 }], vec![wide]),
        ("block boundary", vec![i(0), TOp::Blake3Slots { slots: vec![V(0); 5], len: 65 }], vec![wide]),
        ("merkle", vec![i(0), i(1), i(2), TOp::MerkleNode { bit: V(2), cur: [V(0), V(1)], sib: [V(1), C(3)] },
            TOp::AssertEq(V(3), V(4))], vec![wide, 5, 1]),
        ("koalabear", vec![i(0), i(1), TOp::Kb(KbOp::Add, V(0), V(1)), TOp::Kb(KbOp::Mul, V(2), V(0)),
            TOp::Kb(KbOp::Sub, V(3), C(5)), TOp::Add(V(4), C(0)), TOp::Kb(KbOp::Mul, V(5), V(5)),
            TOp::AssertEq(V(6), C(9))], vec![12345, 0x7e00_1234]),
        ("wide koalabear", vec![i(0), TOp::Mul(V(0), V(0)), TOp::Kb(KbOp::Sub, V(1), V(0))], vec![77]),
        ("dead", vec![i(0), i(1), TOp::Add(V(0), V(1)), TOp::Mul(V(2), V(1)), TOp::ToBytes(V(3)),
            TOp::Square(V(4)), TOp::Transpose(vec![V(5)]), i(2), TOp::AssertNonZero(V(1))],
            vec![wide, 6, 7]),
        ("kept condition", vec![i(0), TOp::FromBytes(vec![V(0)]), TOp::Blake3Slots { slots: vec![], len: 0 }],
            vec![4]),
        ("repeated input", vec![i(0), i(0), TOp::FromBytes(vec![V(0)]), TOp::AssertNonZero(V(1))], vec![44]),
        ("mixed selector", vec![i(0), TOp::Select(V(0), C(1), C(2)), TOp::Select(V(0), V(0), C(2)),
            i(1), TOp::Select(V(3), V(1), C(9))], vec![1, 1]),
        ("byte chain", vec![i(0), i(1), i(2), TOp::AssertEq(V(0), V(1)), TOp::Select(V(2), V(1), C(3)),
            TOp::AssertEq(V(3), C(3)), TOp::ByteBits(V(3))], vec![3, 3, 0]),
    ]
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    match args[1].as_str() {
        "chosen" => {
            for (name, ops, inputs) in chosen() {
                run(&name.replace(' ', "-"), ops, inputs);
            }
            let mut r = Rng(0x2545_f491_4f6c_dd1d);
            for k in 0..8 {
                let (ops, inputs) = random(&mut r, 12);
                run(&format!("random-{k}"), ops, inputs);
            }
        }
        "random" => {
            let mut r = Rng(0x9e37_79b9_7f4a_7c15);
            for k in 0..args[2].parse().unwrap() {
                let size = 5 + r.below(40);
                let (ops, inputs) = random(&mut r, size);
                run(&format!("random-{k}"), ops, inputs);
            }
            // Chunk and tree boundaries of the hash.
            for len in [63usize, 64, 65, 128, 1023, 1024, 1025, 2048, 2049, 3072, 3073, 4096, 5120, 7000] {
                let slots = (0..len.div_ceil(16)).map(|k| Opd::Var(k as u32 % 3)).collect();
                let ops = vec![TOp::Input(0), TOp::Input(1), TOp::Input(2), TOp::Blake3Slots { slots, len }];
                run(&format!("length-{len}"), ops, vec![1, 2, 3]);
            }
        }
        arg => panic!("unknown argument {arg}"),
    }
}
