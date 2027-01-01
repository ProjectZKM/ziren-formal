//! Export the constraints, memory lookups and preprocessed rows of the recursion chips.
//! The symbolic builders are the ones the pinned machine uses for its own chips.
use std::{collections::HashMap, fmt::Write, sync::Arc};

use p3_air::{BaseEntry, BaseLeaf, PairCol, SymbolicExpression, VirtualPairCol};
use p3_field::{PrimeCharacteristicRing, PrimeField32};
use p3_koala_bear::KoalaBear;
use p3_symmetric::Permutation;
use zkm_pcs::{
    air::{capture_machine_constraints, LookupScope, MachineAir},
    inner_perm,
    keccak_layers::is_layered_chip,
    koala_bear_poseidon2::KoalaBearPoseidon2,
    Chip, LookupKind, StarkMachine,
};
use zkm_recursion_core::{
    air::{Block, RecursionPublicValues, RECURSIVE_PROOF_NUM_PV_ELTS},
    instruction::{
        self as instr, HintBitsInstr, HintExt2FeltsInstr, HintInstr, PrefixSumChecksInstr,
    },
    machine::RecursionAir,
    runtime::{BaseAluOpcode, ExtAluOpcode},
    Address, Instruction, MemAccessKind, RawProgram, RecursionProgram,
};

type F = KoalaBear;
type Air = RecursionAir<F, 3>;
/// The wrap machine is the only one built with another degree parameter.
type Wrap = RecursionAir<F, 9>;
type Expr = SymbolicExpression<F>;

fn number(x: F) -> String {
    x.as_canonical_u32().to_string()
}

/// Structurally equal terms receive one index. A shared term is bound once when
/// `share` is set. Every other term is printed in full.
struct Printer {
    share: bool,
    nodes: Vec<(String, Vec<usize>)>,
    index: HashMap<(String, Vec<usize>), usize>,
    seen: HashMap<*const Expr, usize>,
    uses: Vec<usize>,
    names: HashMap<usize, String>,
    lines: Vec<String>,
}

impl Printer {
    fn new(share: bool) -> Self {
        Self {
            share,
            nodes: vec![],
            index: HashMap::new(),
            seen: HashMap::new(),
            uses: vec![],
            names: HashMap::new(),
            lines: vec![],
        }
    }

    fn intern(&mut self, e: &Arc<Expr>) -> usize {
        if let Some(i) = self.seen.get(&Arc::as_ptr(e)) {
            return *i;
        }
        let (head, args) = match &**e {
            Expr::Leaf(BaseLeaf::Constant(c)) => (number(*c), vec![]),
            Expr::Leaf(BaseLeaf::Variable(v)) => {
                let name = match v.entry {
                    BaseEntry::Preprocessed { offset: 0 } => "p",
                    BaseEntry::Main { offset: 0 } => "m",
                    BaseEntry::Public => "v",
                    _ => panic!("unsupported column {:?}", v.entry),
                };
                (format!("{name} {}", v.index), vec![])
            }
            Expr::Leaf(_) => panic!("unsupported row selector"),
            Expr::Add { x, y, .. } => ("+".into(), vec![self.intern(x), self.intern(y)]),
            Expr::Sub { x, y, .. } => ("-".into(), vec![self.intern(x), self.intern(y)]),
            Expr::Mul { x, y, .. } => ("*".into(), vec![self.intern(x), self.intern(y)]),
            Expr::Neg { x, .. } => ("-".into(), vec![self.intern(x)]),
        };
        let node = (head, args);
        let next = self.nodes.len();
        let id = *self.index.entry(node.clone()).or_insert(next);
        if id == next {
            for i in &node.1 {
                self.uses[*i] += 1;
            }
            self.nodes.push(node);
            self.uses.push(0);
        }
        self.seen.insert(Arc::as_ptr(e), id);
        id
    }

    fn print(&mut self, id: usize) -> String {
        if let Some(name) = self.names.get(&id) {
            return name.clone();
        }
        let (head, args) = self.nodes[id].clone();
        let args: Vec<_> = args.into_iter().map(|i| self.print(i)).collect();
        let text = match args.as_slice() {
            [] => return head,
            [x] => format!("({head}{x})"),
            [x, y] => format!("({x} {head} {y})"),
            _ => unreachable!(),
        };
        if !self.share || self.uses[id] < 2 {
            return text;
        }
        let name = format!("t{}", self.names.len());
        self.lines.push(format!("let {name} := {text}"));
        self.names.insert(id, name.clone());
        name
    }
}

/// The affine form that the lookup argument evaluates.
fn affine(e: &VirtualPairCol<F>) -> String {
    let mut terms: Vec<String> = e
        .column_weights()
        .iter()
        .map(|(col, w)| {
            let col = match col {
                PairCol::Preprocessed(i) => format!("p {i}"),
                PairCol::Main(i) => format!("m {i}"),
            };
            if *w == F::ONE {
                col
            } else {
                format!("{} * {col}", number(*w))
            }
        })
        .collect();
    let c = e.constant_term();
    if c != F::ZERO || terms.is_empty() {
        terms.push(number(c));
    }
    terms.join(" + ")
}

fn accesses(out: &mut String, name: &str, lookups: &[zkm_pcs::Lookup<F>]) {
    writeln!(out, "def {name} (p m : Nat → K) : List (Access K) := [").unwrap();
    let rows: Vec<_> = lookups
        .iter()
        .map(|l| {
            assert!(
                l.kind == LookupKind::Memory && l.scope == LookupScope::Local,
                "unsupported lookup"
            );
            let [addr, values @ ..] = l.values.as_slice() else {
                panic!("empty lookup")
            };
            assert_eq!(values.len(), 5);
            let values: Vec<_> = values.iter().map(affine).collect();
            format!(
                "  ⟨{}, ![{}], {}⟩",
                affine(addr),
                values.join(", "),
                affine(&l.multiplicity)
            )
        })
        .collect();
    writeln!(out, "{}]\n", rows.join(",\n")).unwrap();
}

fn chip<const D: usize>(air: RecursionAir<F, D>, name: &str, share: bool) -> String {
    let captured = capture_machine_constraints(&air);
    assert!(captured.extension_constraints().is_empty());
    let mut printer = Printer::new(share);
    let roots: Vec<_> = captured
        .base_constraints()
        .iter()
        .cloned()
        .map(Arc::new)
        .collect();
    let roots: Vec<_> = roots.iter().map(|e| printer.intern(e)).collect();
    let rows: Vec<_> = roots
        .into_iter()
        .map(|i| format!("  {}", printer.print(i)))
        .collect();
    let mut out = format!("namespace {name}\n\n");
    writeln!(
        out,
        "/-- {} preprocessed and {} main columns. -/",
        p3_air::BaseAir::<F>::preprocessed_width(&air),
        p3_air::BaseAir::<F>::width(&air)
    )
    .unwrap();
    writeln!(out, "def constraints (p m v : Nat → K) : List K :=").unwrap();
    for line in &printer.lines {
        writeln!(out, "  {line}").unwrap();
    }
    writeln!(out, "  [\n{}]\n", rows.join(",\n")).unwrap();
    let chip = Chip::new(air);
    accesses(&mut out, "sends", &chip.sends);
    accesses(&mut out, "receives", &chip.receives);
    writeln!(out, "end {name}\n").unwrap();
    out
}

/// Distinct sentinel values for the operands of one instruction.
struct Symbols {
    seed: u32,
    names: HashMap<F, String>,
}

impl Symbols {
    fn new(seed: u32) -> Self {
        Self {
            seed,
            names: HashMap::new(),
        }
    }
    fn get(&mut self, name: impl Into<String>) -> F {
        let x = F::from_u32(self.seed + 17 * self.names.len() as u32);
        assert!(self.names.insert(x, name.into()).is_none());
        x
    }
    fn addr(&mut self, name: impl Into<String>) -> Address<F> {
        Address(self.get(name))
    }
    fn show(&self, x: F) -> String {
        if x == F::ZERO || x == F::ONE {
            return number(x);
        }
        if x == F::NEG_ONE {
            return "-1".into();
        }
        if let Some(name) = self.names.get(&x) {
            return name.clone();
        }
        format!(
            "-{}",
            self.names.get(&-x).expect("unrecognized preprocessed cell")
        )
    }
}

fn table<const D: usize>(
    air: &RecursionAir<F, D>,
    instructions: Vec<Instruction<F>>,
) -> Vec<Vec<F>> {
    let width = p3_air::BaseAir::<F>::preprocessed_width(air);
    let program = RecursionProgram::new(RawProgram::from_linear(instructions), 0, vec![], None);
    let trace = air.generate_preprocessed_trace(&program).unwrap();
    trace.values.chunks(width).map(<[F]>::to_vec).collect()
}

/// The slots of one instruction, for operands chosen by `build`. Every later
/// slot of the table is zero. Further instructions fill the slots in order.
fn encode<const D: usize>(
    air: &RecursionAir<F, D>,
    slots: usize,
    build: impl Fn(&mut Symbols) -> Instruction<F>,
) -> Vec<Vec<String>> {
    let run = |seed| {
        let mut symbols = Symbols::new(seed);
        let instruction = build(&mut symbols);
        let cells = table(air, vec![instruction.clone()]).concat();
        let width = p3_air::BaseAir::<F>::preprocessed_width(air) / slots;
        let used = cells
            .chunks(width)
            .rposition(|c| c.iter().any(|x| *x != F::ZERO))
            .unwrap()
            + 1;
        let entry: Vec<_> = cells.chunks(width).take(used).map(<[F]>::to_vec).collect();
        // The public values table keeps its first commitment only.
        if !matches!(air, RecursionAir::PublicValues(_)) {
            let copies = 2 * slots + 1;
            let cells = table(air, vec![instruction; copies]).concat();
            for (i, chunk) in cells.chunks(width).enumerate() {
                if i < copies * used {
                    assert_eq!(chunk, entry[i % used], "slot {i} differs");
                } else {
                    assert!(chunk.iter().all(|x| *x == F::ZERO), "nonzero padding");
                }
            }
        }
        entry
            .iter()
            .map(|slot| slot.iter().map(|x| symbols.show(*x)).collect::<Vec<_>>())
            .collect::<Vec<_>>()
    };
    let (first, second) = (run(1_000_003), run(77_000_111));
    assert_eq!(first, second, "encoding depends on the operand values");
    first
}

fn single(rows: Vec<Vec<String>>) -> String {
    let [row] = rows.as_slice() else {
        panic!("expected one slot")
    };
    format!("[{}]", row.join(", "))
}

/// Encode with a symbolic multiplicity and again with zero.
fn by_mult(f: impl Fn(bool) -> String) -> String {
    let (live, dead) = (f(false), f(true));
    if live.replace("mult", "0") == dead {
        live
    } else {
        format!("if mult = 0 then {dead} else {live}")
    }
}

fn encoders<const D: usize>() -> String {
    let mut out = String::new();
    let base = RecursionAir::<F, D>::BaseAlu(Default::default());
    let ext = RecursionAir::<F, D>::ExtAlu(Default::default());
    use BaseAluOpcode::*;
    use ExtAluOpcode::*;
    let base_ops = [
        ("add", AddF),
        ("sub", SubF),
        ("mul", MulF),
        ("div", DivF),
        ("assert", DivFAssert),
    ];
    let ext_ops = [
        ("add", AddE),
        ("sub", SubE),
        ("mul", MulE),
        ("div", DivE),
        ("assert", DivEAssert),
    ];
    writeln!(
        out,
        "def baseRow (o : Arith) (out in1 in2 mult : K) : List K :=\n  match o with"
    )
    .unwrap();
    let set = |s: &mut Symbols, dead: bool, i: Instruction<F>| -> Instruction<F> {
        let [a, b, c] = ["out", "in1", "in2"].map(|n| s.addr(n));
        let m = if dead { F::ZERO } else { s.get("mult") };
        match i {
            Instruction::BaseAlu(mut i) => {
                (i.addrs.out, i.addrs.in1, i.addrs.in2, i.mult) = (a, b, c, m);
                Instruction::BaseAlu(i)
            }
            Instruction::ExtAlu(mut i) => {
                (i.addrs.out, i.addrs.in1, i.addrs.in2, i.mult) = (a, b, c, m);
                Instruction::ExtAlu(i)
            }
            _ => unreachable!(),
        }
    };
    for (name, op) in base_ops {
        let row = by_mult(|dead| {
            single(encode(&base, 4, |s| {
                set(s, dead, instr::base_alu(op, 0, 0, 0, 0))
            }))
        });
        writeln!(out, "  | .{name} => {row}").unwrap();
    }
    writeln!(
        out,
        "\ndef extRow (o : Arith) (out in1 in2 mult : K) : List K :=\n  match o with"
    )
    .unwrap();
    for (name, op) in ext_ops {
        let row = by_mult(|dead| {
            single(encode(&ext, 4, |s| {
                set(s, dead, instr::ext_alu(op, 0, 0, 0, 0))
            }))
        });
        writeln!(out, "  | .{name} => {row}").unwrap();
    }

    let constant = RecursionAir::<F, D>::MemoryConst(Default::default());
    writeln!(
        out,
        "\ndef constRow (write : Bool) (addr : K) (val : Block K) (mult : K) : List K :=\n  match write with"
    )
    .unwrap();
    for (name, kind) in [
        ("true", MemAccessKind::Write),
        ("false", MemAccessKind::Read),
    ] {
        let row = single(encode(&constant, 2, |s| {
            let value = Block(core::array::from_fn(|i| s.get(format!("val {i}"))));
            let Instruction::Mem(mut i) = instr::mem_block(kind, 0, 0, value) else {
                unreachable!()
            };
            i.addrs.inner = s.addr("addr");
            i.mult = s.get("mult");
            Instruction::Mem(i)
        }));
        writeln!(out, "  | {name} => {row}").unwrap();
    }

    // Three instructions place their hinted outputs in the same table.
    let variable = RecursionAir::<F, D>::MemoryVar(Default::default());
    let outputs = |s: &mut Symbols| -> [(Address<F>, F); 5] {
        core::array::from_fn(|i| (s.addr(format!("addr{i}")), s.get(format!("mult{i}"))))
    };
    let hints = [
        encode(&variable, 2, |s| {
            Instruction::Hint(HintInstr {
                output_addrs_mults: outputs(s).to_vec(),
            })
        }),
        encode(&variable, 2, |s| {
            let output_addrs_mults = outputs(s).to_vec();
            Instruction::HintBits(HintBitsInstr {
                output_addrs_mults,
                input_addr: s.addr("input"),
            })
        }),
        encode(&variable, 2, |s| {
            let output_addrs_mults = outputs(s);
            Instruction::HintExt2Felts(Box::new(HintExt2FeltsInstr {
                output_addrs_mults,
                input_addr: s.addr("input"),
            }))
        }),
    ];
    let slots: Vec<_> = (0..5)
        .map(|i| vec![format!("addr{i}"), format!("mult{i}")])
        .collect();
    assert!(hints.iter().all(|h| *h == slots), "unexpected hint slots");
    writeln!(
        out,
        "\ndef hintRow (addr mult : K) : List K := [addr, mult]"
    )
    .unwrap();

    let select = RecursionAir::<F, D>::Select(Default::default());
    let row = single(encode(&select, 1, |s| {
        let Instruction::Select(mut i) = instr::select(0, 0, 0, 0, 0, 0, 0) else {
            unreachable!()
        };
        i.addrs.bit = s.addr("bit");
        i.addrs.out1 = s.addr("out1");
        i.addrs.out2 = s.addr("out2");
        i.addrs.in1 = s.addr("in1");
        i.addrs.in2 = s.addr("in2");
        i.mult1 = s.get("mult1");
        i.mult2 = s.get("mult2");
        Instruction::Select(i)
    }));
    writeln!(
        out,
        "\ndef selectRow (bit out1 out2 in1 in2 mult1 mult2 : K) : List K :=\n  {row}"
    )
    .unwrap();

    let limbs = RecursionAir::<F, D>::Ext2Felt(Default::default());
    let row = single(encode(&limbs, 1, |s| {
        let input_addr = s.addr("input");
        let output_addrs_mults = core::array::from_fn(|i| {
            (
                s.addr(format!("(out {i}).1")),
                s.get(format!("(out {i}).2")),
            )
        });
        Instruction::Ext2Felts(Box::new(HintExt2FeltsInstr {
            output_addrs_mults,
            input_addr,
        }))
    }));
    writeln!(
        out,
        "\ndef limbsRow (input : K) (out : Fin 5 → K × K) : List K :=\n  {row}"
    )
    .unwrap();

    let prefix = RecursionAir::<F, D>::PrefixSumChecks(Default::default());
    let rows = encode(&prefix, 1, |s| {
        let mut list = |name: &str| {
            (0..3)
                .map(|i| s.get(format!("({name} {i})")))
                .collect::<Vec<_>>()
        };
        let addrs = |xs: Vec<F>| xs.into_iter().map(Address).collect::<Vec<_>>();
        let (x1, x2) = (addrs(list("x")), addrs(list("y")));
        let (accs, field_accs) = (addrs(list("acc")), addrs(list("felt")));
        let (acc_mults, field_acc_mults) = (list("accMult"), list("feltMult"));
        Instruction::PrefixSumChecks(Box::new(PrefixSumChecksInstr {
            addrs: zkm_recursion_core::PrefixSumChecksIo {
                zero: s.addr("zero"),
                one: s.addr("one"),
                x1,
                x2,
                accs,
                field_accs,
            },
            acc_mults,
            field_acc_mults,
        }))
    });
    // Each row reads the outputs of the previous row, or the seeds.
    let names = |i: usize| {
        let (acc, felt) = match i {
            0 => ("one".to_string(), "zero".to_string()),
            _ => (format!("(acc {})", i - 1), format!("(felt {})", i - 1)),
        };
        [
            ("x", format!("(x {i})")),
            ("y", format!("(y {i})")),
            ("acc", acc),
            ("next", format!("(acc {i})")),
            ("nextMult", format!("(accMult {i})")),
            ("felt", felt),
            ("feltNext", format!("(felt {i})")),
            ("feltMult", format!("(feltMult {i})")),
        ]
    };
    let general: Vec<Vec<String>> = rows
        .iter()
        .enumerate()
        .map(|(i, row)| {
            row.iter()
                .map(|cell| {
                    names(i)
                        .into_iter()
                        .find(|(_, x)| x == cell)
                        .map_or(cell.clone(), |(n, _)| n.to_string())
                })
                .collect()
        })
        .collect();
    assert_eq!(general.len(), 3);
    assert!(general.iter().all(|r| *r == general[0]), "irregular chain");
    writeln!(
        out,
        "\ndef prefixRow (x y acc next nextMult felt feltNext feltMult : K) : List K :=\n  {}",
        single(vec![general[0].clone()])
    )
    .unwrap();
    let chain: Vec<_> = rows
        .iter()
        .map(|r| format!("  [{}]", r.join(", ")))
        .collect();
    writeln!(
        out,
        "\n/-- The rows of one instruction with three bits. -/\n\
         def chainRows (one zero : K) (x y acc accMult felt feltMult : Nat → K) : List (List K) := [\n{}]",
        chain.join(",\n")
    )
    .unwrap();

    let public = RecursionAir::<F, D>::PublicValues(Default::default());
    let rows = encode(&public, 1, |s| {
        let addrs: [Address<F>; RECURSIVE_PROOF_NUM_PV_ELTS] =
            core::array::from_fn(|i| s.addr(format!("pv{i}")));
        let values: &RecursionPublicValues<Address<F>> =
            std::borrow::Borrow::borrow(addrs.as_slice());
        let mut i = instr::commit_public_values::<F>(&Default::default());
        let Instruction::CommitPublicValues(data) = &mut i else {
            unreachable!()
        };
        data.pv_addrs = values.clone();
        i
    });
    assert_eq!(rows.len(), 8);
    let first = zkm_recursion_core::air::NUM_PV_ELMS_TO_HASH;
    for (i, row) in rows.iter().enumerate() {
        let mut expected = vec!["0".to_string(); 8];
        expected[i] = "1".into();
        expected.extend([format!("pv{}", first + i), "-1".into()]);
        assert_eq!(*row, expected, "unexpected public value row");
    }
    writeln!(
        out,
        "\n/-- First digest slot of the public values. -/\ndef digestSlot : Nat := {first}\n\n\
         def commitRow (i : Fin 8) (addr : K) : List K :=\n  \
         (List.range 8).map (fun j => if j = i.val then 1 else 0) ++ [addr, -1]"
    )
    .unwrap();

    let hash = RecursionAir::<F, D>::Poseidon2Wide(Default::default());
    let row = single(encode(&hash, 1, |s| {
        let mut i = instr::poseidon2::<F>([0; 16], [0; 16], [0; 16]);
        let Instruction::Poseidon2(data) = &mut i else {
            unreachable!()
        };
        data.addrs.input = core::array::from_fn(|i| s.addr(format!("input {i}")));
        data.addrs.output = core::array::from_fn(|i| s.addr(format!("(out {i}).1")));
        data.mults = core::array::from_fn(|i| s.get(format!("(out {i}).2")));
        i
    }));
    writeln!(
        out,
        "\ndef hashRow (input : Fin 16 → K) (out : Fin 16 → K × K) : List K :=\n  {row}\n"
    )
    .unwrap();
    out
}

/// The match has no wildcard, so a further chip fails to compile.
fn variant<const D: usize>(air: &RecursionAir<F, D>) -> &'static str {
    match air {
        RecursionAir::MemoryConst(_) => "memoryConst",
        RecursionAir::MemoryVar(_) => "memoryVar",
        RecursionAir::BaseAlu(_) => "baseAlu",
        RecursionAir::ExtAlu(_) => "extAlu",
        RecursionAir::Poseidon2Wide(_) => "poseidon2Wide",
        RecursionAir::Select(_) => "select",
        RecursionAir::Ext2Felt(_) => "ext2Felt",
        RecursionAir::PrefixSumChecks(_) => "prefixSumChecks",
        RecursionAir::PublicValues(_) => "publicValues",
    }
}

fn machine<const D: usize>(
    out: &mut String,
    name: &str,
    machine: &StarkMachine<KoalaBearPoseidon2, RecursionAir<F, D>>,
) {
    let chips = machine.chips();
    for chip in chips {
        assert!(!is_layered_chip(&chip.name()), "unexpected Keccak chip");
    }
    let names: Vec<_> = chips
        .iter()
        .map(|c| format!(".{}", variant(&c.air)))
        .collect();
    writeln!(
        out,
        "def {name}Chips : List ChipName := [{}]\n",
        names.join(", ")
    )
    .unwrap();
}

fn list(xs: impl IntoIterator<Item = F>) -> String {
    format!(
        "[{}]",
        xs.into_iter().map(number).collect::<Vec<_>>().join(", ")
    )
}

/// The chips other than the hash chip, which do not depend on the degree parameter.
fn plain<const D: usize>() -> String {
    type A<const D: usize> = RecursionAir<F, D>;
    [
        chip(A::<D>::Ext2Felt(Default::default()), "Ext2Felt", false),
        chip(A::<D>::BaseAlu(Default::default()), "BaseAlu", false),
        chip(A::<D>::ExtAlu(Default::default()), "ExtAlu", false),
        chip(A::<D>::Select(Default::default()), "Select", false),
        chip(A::<D>::MemoryConst(Default::default()), "MemoryConst", false),
        chip(A::<D>::MemoryVar(Default::default()), "MemoryVar", false),
        chip(A::<D>::PublicValues(Default::default()), "PublicValues", false),
        chip(
            A::<D>::PrefixSumChecks(Default::default()),
            "PrefixSumChecks",
            false,
        ),
    ]
    .concat()
}

/// Inputs of the further evaluations of the host permutation.
fn inputs() -> Vec<[F; 16]> {
    let unit = |k: usize| core::array::from_fn(|i| if i == k { F::ONE } else { F::ZERO });
    vec![
        [F::ZERO; 16],
        [F::NEG_ONE; 16],
        unit(0),
        unit(15),
        core::array::from_fn(|i| F::from_u32(i as u32)),
        core::array::from_fn(|i| F::from_u32(2_024_033_171u32.wrapping_mul(i as u32 + 3) >> 1)),
    ]
}

fn main() {
    println!("-- @Chips");
    let chips = plain::<3>();
    assert_eq!(chips, plain::<9>(), "a chip depends on the degree");
    print!("{chips}");
    println!("-- @Hash");
    print!(
        "{}",
        chip(
            Air::Poseidon2Wide(Default::default()),
            "Poseidon2Wide",
            true
        )
    );
    let rounds: &[[u32; 16]; 30] = &zkm_primitives::RC_16_30_U32;
    // The host permutation is built from a second table.
    for (host, chip) in zkm_primitives::RC_16_30.iter().zip(rounds) {
        assert_eq!(*host, chip.map(F::from_u32), "the two constant tables differ");
    }
    let rows: Vec<_> = rounds
        .iter()
        .map(|r| format!("  {}", list(r.map(F::from_u32))))
        .collect();
    println!(
        "/-- Constants of the pinned round function, in canonical form. -/\n\
         def roundConstants : List (List Nat) := [\n{}]\n",
        rows.join(",\n")
    );
    let input: [F; 16] = core::array::from_fn(|i| F::from_u32(123_456_789 * (i as u32 + 1) + 7));
    println!(
        "/-- One evaluation of the permutation used by the host transcript. -/\n\
         def sampleInput : List Nat := {}\n\ndef sampleOutput : List Nat := {}\n",
        list(input),
        list(inner_perm().permute(input))
    );
    let samples: Vec<_> = inputs()
        .into_iter()
        .map(|x| format!("  ({}, {})", list(x), list(inner_perm().permute(x))))
        .collect();
    println!(
        "/-- Further inputs with the outputs of the same host permutation. -/\n\
         def samples : List (List Nat × List Nat) := [\n{}]\n",
        samples.join(",\n")
    );
    println!("-- @Encoding");
    let rows = encoders::<3>();
    assert_eq!(rows, encoders::<9>(), "an encoding depends on the degree");
    print!("{rows}");
    let mut out = String::new();
    machine(
        &mut out,
        "compress",
        &Air::compress_machine(KoalaBearPoseidon2::default()),
    );
    machine(
        &mut out,
        "shrink",
        &Air::shrink_machine(KoalaBearPoseidon2::default()),
    );
    print!("{out}");
    println!("-- @Wrap");
    print!(
        "{}",
        chip(
            Wrap::Poseidon2Wide(Default::default()),
            "Poseidon2Wide9",
            true
        )
    );
    let mut out = String::new();
    machine(
        &mut out,
        "wrap",
        &Wrap::wrap_machine(KoalaBearPoseidon2::default()),
    );
    print!("{out}");
    eprintln!(
        "PASS recursion chips use memory lookups only, no machine contains a Keccak chip, \
         and only the hash chip depends on the degree"
    );
}
