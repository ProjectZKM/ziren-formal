//! Reader for the fixed arithmetic and lookup subset of the Ziren symbolic printer.
//! The only strings passed to either backend are derived from parsed numbers,
//! known operators and known variable indices. No Lean token becomes host code.

pub const P: u32 = 0x7f00_0001;

#[derive(Debug)]
pub struct Lookup {
    pub send: bool,
    pub kind: &'static str,
    pub offset: usize,
    pub arity: usize,
}

pub struct Air {
    pub width: usize,
    pub constraints: usize,
    pub bindings: Vec<String>,
    pub values: Vec<String>,
    pub lookups: Vec<Lookup>,
}

struct Reader<'a> {
    rest: &'a str,
    width: usize,
    bound: usize,
}

impl Reader<'_> {
    fn take(&mut self, token: &str) -> bool {
        self.rest = self.rest.trim_start();
        if let Some(rest) = self.rest.strip_prefix(token) {
            self.rest = rest;
            true
        } else {
            false
        }
    }

    fn expect(&mut self, token: &str) {
        assert!(
            self.take(token),
            "expected {token:?} before {:?}",
            self.rest.lines().next()
        );
    }

    fn number(&mut self) -> u32 {
        let n = self.rest.bytes().take_while(u8::is_ascii_digit).count();
        let (value, tail) = self.rest.split_at(n);
        assert!(
            value == "0" || !value.starts_with('0'),
            "noncanonical decimal"
        );
        self.rest = tail;
        value.parse().expect("expected a decimal u32")
    }

    // Left-associative + and -, then * at higher precedence. Let references
    // must be in scope. These chips do not use preprocessed or public columns.
    fn expr(&mut self, precedence: u8, depth: usize) -> String {
        assert!(depth < 64, "expression depth");
        let mut left = if self.take("(") {
            let result = self.expr(0, depth + 1);
            self.expect(")");
            result
        } else if self.take("m ") {
            let column = self.number() as usize;
            assert!(column < self.width, "column out of range");
            format!("m[{column}]")
        } else if self.take("t") {
            let temp = self.number() as usize;
            assert!(temp < self.bound, "unbound temporary");
            format!("t{temp}")
        } else {
            let value = self.number();
            assert!(value < P, "noncanonical field constant");
            value.to_string()
        };
        loop {
            let (op, prec) = if precedence <= 2 && self.take("*") {
                ("mul", 2)
            } else if precedence <= 1 && self.take("+") {
                ("add", 1)
            } else if precedence <= 1 && self.take("-") {
                ("sub", 1)
            } else {
                break;
            };
            let right = self.expr(prec + 1, depth + 1);
            left = format!("zf_air_{op}({left}, {right})");
        }
        left
    }

    fn list(&mut self) -> Vec<String> {
        self.expect("[");
        let mut values = vec![self.expr(0, 0)];
        while self.take(",") {
            values.push(self.expr(0, 0));
        }
        self.expect("]");
        values
    }

    fn messages(&mut self, send: bool, air: &mut Air) {
        self.expect(if send { "def sends" } else { "def receives" });
        self.expect("(p m : Nat → K) : List (Lookup K) := [");
        loop {
            self.expect("⟨.");
            let (kind, arity) = if self.take("memory") {
                ("Memory", 7)
            } else if self.take("state") {
                ("State", 4)
            } else if self.take("program") {
                assert!(send, "unexpected program receive");
                ("Program", 14)
            } else if self.take("precompileChain") {
                ("PrecompileChain", if self.width == 166 { 5 } else { 38 })
            } else {
                self.expect("byte");
                assert!(send, "unexpected Byte receive");
                ("Byte", 5)
            };
            self.expect(",");
            let fields = self.list();
            assert_eq!(fields.len(), arity, "wrong message arity");
            if kind == "Byte" {
                assert!(
                    matches!(fields[0].as_str(), "0" | "2" | "4" | "5" | "6" | "8" | "10"),
                    "unsupported Byte operation"
                );
            }
            self.expect(",");
            let offset = air.values.len();
            air.values.push(self.expr(0, 0));
            air.values.extend(fields);
            air.lookups.push(Lookup {
                send,
                kind,
                offset,
                arity,
            });
            self.expect("⟩");
            if !self.take(",") {
                break;
            }
        }
        self.expect("]");
    }
}

pub fn parse(name: &str, source: &str) -> Air {
    let (width, constraints) = match name {
        "ShaExtend" => (166, 78),
        "ShaCompress" => (249, 445),
        "Jump" => (50, 44),
        "MemoryBump" => (14, 5),
        _ => panic!("unknown chip"),
    };
    let mut reader = Reader {
        rest: source,
        width,
        bound: 0,
    };
    if name.starts_with("Sha") {
        reader.expect(&format!(
            "-- Generated by Projects/Ziren/ZkmCoreMachine/Hash/check.py. Do not edit.
module

public import Projects.Ziren.ZkmCoreMachine.Poseidon2.Spec

set_option linter.unusedVariables false
set_option maxRecDepth 100000

@[expose] public section
namespace Ziren.Hash.{name}
open Spec.Ziren.Core

variable {{K : Type}} [Field K]"
        ));
    }
    reader.expect(&format!(
        "/-- {width} main columns and {constraints} constraints. -/
def constraints (p m v : Nat → K) : List K :="
    ));
    let mut bindings = Vec::new();
    while reader.take("let t") {
        assert_eq!(
            reader.number() as usize,
            bindings.len(),
            "nonsequential let"
        );
        reader.expect(":=");
        bindings.push(reader.expr(0, 0));
        reader.bound += 1;
    }
    let values = reader.list();
    assert_eq!(values.len(), constraints, "wrong constraint count");
    let mut air = Air {
        width,
        constraints,
        bindings,
        values,
        lookups: Vec::new(),
    };
    reader.bound = 0;
    reader.messages(true, &mut air);
    reader.messages(false, &mut air);
    if name.starts_with("Sha") {
        reader.expect(&format!("end Ziren.Hash.{name}"));
    }
    assert!(reader.rest.trim().is_empty(), "unexpected declaration");
    air
}
