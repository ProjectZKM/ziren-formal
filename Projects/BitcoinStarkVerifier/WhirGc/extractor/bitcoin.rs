//! Monitor the pinned translator and the Boolean gadgets it actually invokes.
#![allow(dead_code)]
include!("types.rs");

trait CircuitTrait {
    fn zero(&self) -> usize;
    fn one(&self) -> usize;
    fn and_wire(&mut self, x: usize, y: usize) -> usize;
    fn or_wire(&mut self, x: usize, y: usize) -> usize;
    fn xor_wire(&mut self, x: usize, y: usize) -> usize;
}

mod gates {
    use super::CircuitTrait;
    include!("gates.rs");
    pub fn upper(b: &mut impl CircuitTrait, xs: &[usize]) -> usize {
        is_zero(b, xs)
    }
}

#[derive(Default)]
struct Probe {
    bits: Vec<bool>,
    ands: Vec<Option<(usize, usize)>>,
    inputs: [Vec<usize>; 2],
    checks: Vec<(usize, &'static str)>,
    call: Option<(KbOp, Vec<usize>)>,
}

impl Probe {
    fn wire(&mut self, value: bool) -> usize {
        self.bits.push(value);
        self.ands.push(None);
        self.bits.len() - 1
    }

    fn record(&mut self, w: &[usize], check: usize, low: bool) {
        let i = self
            .inputs
            .iter()
            .position(|v| {
                w == if low {
                    &v[..gates::BITS]
                } else {
                    &v[gates::BITS..]
                }
            })
            .expect("unknown check input");
        let name = if low {
            ["lowL", "lowR"]
        } else {
            ["highL", "highR"]
        };
        self.checks.push((check, name[i]));
    }

    // Follow only the conjunction that reaches the actual output bit.
    fn guards(&self, mut root: usize) -> Vec<&'static str> {
        let mut guards = Vec::new();
        while root != self.one() {
            let (prev, check) = self.ands[root].expect("unknown check fold");
            guards.push(
                self.checks
                    .iter()
                    .find(|c| c.0 == check)
                    .expect("unknown check")
                    .1,
            );
            root = prev;
        }
        guards.reverse();
        guards
    }
}

impl CircuitTrait for Probe {
    fn zero(&self) -> usize {
        0
    }
    fn one(&self) -> usize {
        1
    }
    fn and_wire(&mut self, x: usize, y: usize) -> usize {
        let i = self.wire(self.bits[x] & self.bits[y]);
        self.ands[i] = Some((x, y));
        i
    }
    fn or_wire(&mut self, x: usize, y: usize) -> usize {
        self.wire(self.bits[x] | self.bits[y])
    }
    fn xor_wire(&mut self, x: usize, y: usize) -> usize {
        self.wire(self.bits[x] ^ self.bits[y])
    }
}

fn is_zero(b: &mut Probe, xs: &[usize]) -> usize {
    let check = gates::upper(b, xs);
    b.record(xs, check, false);
    check
}

// Each wrapper delegates to the real gate constructor.
mod koala {
    use super::*;
    pub use gates::{constant, BITS};
    pub fn is_canonical(b: &mut Probe, xs: &[usize]) -> usize {
        let check = gates::is_canonical(b, xs);
        b.record(xs, check, true);
        check
    }
    macro_rules! wrap {
        ($name:ident, $op:ident) => {
            pub fn $name(b: &mut Probe, x: &gates::Fp, y: &gates::Fp) -> gates::Fp {
                assert_eq!(x, &b.inputs[0][..BITS]);
                assert_eq!(y, &b.inputs[1][..BITS]);
                let out = gates::$name(b, x, y);
                assert_eq!(out.len(), BITS);
                assert!(b.call.replace((KbOp::$op, out.clone())).is_none());
                out
            }
        };
    }
    wrap!(add, Add);
    wrap!(sub, Sub);
    wrap!(mul, Mul);
}

mod tower {
    pub fn constant(_: &mut super::Probe, _: u128, _: usize) -> Vec<usize> {
        unreachable!("unexpected tower call")
    }
}

const SHAPES: [&str; 4] = ["literal", "full", "narrow", "prior"];

fn run(kind: KbOp, shapes: [&str; 2], words: [u128; 2]) {
    let b = &mut Probe::default();
    let zero = b.wire(false);
    let mut ok = b.wire(true);
    let mut canonical = [false; 3];
    let mut vars = vec![None; 3];
    let mut reads = [0u32; 2];
    let [x, y] = [0, 1].map(|i| {
        let v = words[i];
        if shapes[i] == "literal" {
            b.inputs[i] = (0..W).map(|j| ((v >> j) & 1) as usize).collect();
            return Opd::Const(v);
        }
        let width = if shapes[i] == "full" { W } else { gates::BITS };
        canonical[i] = shapes[i] == "prior";
        let mut wires: Vec<_> = (0..width).map(|j| b.wire(v >> j & 1 == 1)).collect();
        wires.resize(W, zero);
        b.inputs[i] = wires.clone();
        vars[i] = Some(wires.into_boxed_slice());
        reads[i] = 1;
        Opd::Var(i as u32)
    });
    let k = 0;
    let next = 2u32;
    let op = &TOp::Kb(kind, x, y);
    let mut checks = Vec::new();
    let mut outs = Vec::new();
    include!("branch.rs");
    assert_eq!(reads, [0, 0]);
    let (gate, result) = b.call.as_ref().expect("missing arithmetic");
    assert_eq!(outs.len(), 1);
    assert_eq!(outs[0].len(), W);
    assert_eq!(&outs[0][..gates::BITS], result);
    assert!(outs[0][gates::BITS..].iter().all(|&i| i == zero));
    println!(
        "{kind:?} {} {} {gate:?} {} {}",
        shapes[0],
        shapes[1],
        canonical[2],
        b.guards(ok).join(" ")
    );
    let [a, c] = words;
    let valid = a < KB_PRIME && c < KB_PRIME;
    assert_eq!(b.bits[ok], valid);
    if valid {
        let got = outs[0]
            .iter()
            .enumerate()
            .fold(0u128, |acc, (j, &i)| acc | ((b.bits[i] as u128) << j));
        assert_eq!(got, kind.apply(a, c));
    }
}

fn main() {
    assert_eq!(gates::BITS, 31);
    assert_eq!(W, 128);
    assert_eq!(gates::P as u128, KB_PRIME);
    for kind in [KbOp::Add, KbOp::Sub, KbOp::Mul] {
        for left in SHAPES {
            for right in SHAPES {
                for pair in [[7, 11], [0, 0], [0, 1], [KB_PRIME - 1, KB_PRIME - 2]] {
                    run(kind, [left, right], pair);
                }
            }
        }
        for value in [KB_PRIME, (1 << 31) - 1] {
            run(kind, ["narrow", "prior"], [value, 1]);
            run(kind, ["prior", "narrow"], [1, value]);
        }
        for value in [KB_PRIME, (1 << 31) - 1, 1 << 31, 1 << 127] {
            run(kind, ["full", "prior"], [value, 1]);
            run(kind, ["prior", "full"], [1, value]);
        }
    }
}
