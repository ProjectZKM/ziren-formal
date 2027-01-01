//! Export the terms that the recursive verifier computes for the fraction of a lookup at the
//! leaves of the GKR circuit, from the pinned `Lookup::eval` on symbolic values, and for the
//! equality table of the seeds, from the pinned `partial_lagrange_symbolic`.
//!
//! The term of a lookup depends on its numbers of columns only. One term is printed for each
//! such shape, with its constants and columns by position. The probe records every lookup of
//! the core machine, of its global proofs and of the recursion machines, and compares it with
//! the term of its shape and with the native evaluation on a random row.
mod stream;

use std::{
    collections::{BTreeMap, BTreeSet, HashMap},
    fmt::Write,
};

use p3_air::{BaseAir, PairCol, VirtualPairCol};
use p3_field::{PrimeCharacteristicRing, PrimeField32};
use zkm_core_machine::MipsAir;
use zkm_pcs::{air::MachineAir, koala_bear_poseidon2::KoalaBearPoseidon2, Chip, Lookup};
use zkm_primitives::types::RecursionProgramType;
use zkm_recursion_circuit::{logup_gkr::partial_lagrange_symbolic, CircuitConfig};
use zkm_recursion_compiler::{
    config::{InnerConfig, OuterConfig},
    ir::{Builder, SymbolicExt},
};
use zkm_recursion_core::{machine::RecursionAir, stark::KoalaBearPoseidon2Outer};

use stream::{decode, number, Arg, Reg, Stream, E, EF, F};

#[derive(Clone, PartialEq, Eq, Debug)]
enum Term {
    Const(u32),
    Input(String),
    Op(&'static str, Vec<Term>),
}

/// Record one computation on named registers and return the terms of its results.
fn record<C: CircuitConfig<F = F, EF = EF>>(
    stage: RecursionProgramType,
    run: impl FnOnce(&mut Builder<C>, &mut dyn FnMut(&mut Builder<C>, String) -> E) -> Vec<E>,
) -> Vec<Term> {
    let mut b = Builder::<C>::new(stage);
    let mut terms: HashMap<Reg, Term> = HashMap::new();
    let out = {
        let mut fresh = |b: &mut Builder<C>, name: String| -> E {
            let x: E = b.uninit();
            terms.insert(Reg::E(x.idx), Term::Input(name));
            x
        };
        run(&mut b, &mut fresh)
    };
    for op in &b.into_operations().vec {
        let (z, head, args) = decode(op);
        let mut args: Vec<Term> = args
            .iter()
            .map(|a| match a {
                Arg::R(x) => terms.get(x).expect("undefined register").clone(),
                Arg::K(k) => Term::Const(k.as_canonical_u32()),
            })
            .collect();
        let term = if head == "imm" { args.pop().unwrap() } else { Term::Op(head, args) };
        assert!(terms.insert(z, term).is_none(), "a register is assigned twice");
    }
    out.iter().map(|x| terms[&Reg::E(x.idx)].clone()).collect()
}

/// The numerator and the denominator of a lookup at a row.
fn fraction<C: CircuitConfig<F = F, EF = EF>>(
    lookup: &Lookup<F>,
    prep: usize,
    main: usize,
    stage: RecursionProgramType,
) -> Vec<Term> {
    record::<C>(stage, |b, fresh| {
        let prep: Vec<E> = (0..prep).map(|i| fresh(b, format!("p {i}"))).collect();
        let main: Vec<E> = (0..main).map(|i| fresh(b, format!("m {i}"))).collect();
        let alpha: SymbolicExt<F, EF> = fresh(b, "alpha".to_string()).into();
        let betas: Vec<SymbolicExt<F, EF>> =
            (0..=lookup.values.len()).map(|i| fresh(b, format!("beta {i}")).into()).collect();
        let (n, d) = lookup.eval::<SymbolicExt<F, EF>, E>(Some(&prep), &main, alpha, &betas);
        vec![b.eval(n), b.eval(d)]
    })
}

/// The affine forms of a lookup: the multiplicity, then the values.
fn forms(lookup: &Lookup<F>) -> Vec<&VirtualPairCol<F>> {
    std::iter::once(&lookup.multiplicity).chain(&lookup.values).collect()
}

fn column(c: &PairCol) -> String {
    match c {
        PairCol::Preprocessed(i) => format!("p {i}"),
        PairCol::Main(i) => format!("m {i}"),
    }
}

/// Number of columns of each affine form.
fn shape(lookup: &Lookup<F>) -> Vec<usize> {
    forms(lookup).iter().map(|f| f.column_weights().len()).collect()
}

/// The kind, then the constant and the weights of each form.
fn constants(lookup: &Lookup<F>) -> Vec<u32> {
    let mut out = vec![lookup.argument_index() as u32];
    for f in forms(lookup) {
        out.push(f.constant_term().as_canonical_u32());
        out.extend(f.column_weights().iter().map(|(_, w)| w.as_canonical_u32()));
    }
    out
}

fn columns(lookup: &Lookup<F>) -> Vec<String> {
    forms(lookup).iter().flat_map(|f| f.column_weights().iter().map(|(c, _)| column(c))).collect()
}

/// A lookup of the same shape and kind whose constants and columns are all distinct.
fn marked(lookup: &Lookup<F>) -> Lookup<F> {
    let (mut constant, mut col) = (1000, 0);
    let mut form = |n: usize| {
        let c = F::from_u32(constant);
        constant += 1;
        let weights = (0..n)
            .map(|_| {
                let pair = (PairCol::Main(col), F::from_u32(constant));
                constant += 1;
                col += 1;
                pair
            })
            .collect();
        VirtualPairCol::new(weights, c)
    };
    let mut forms: Vec<_> = shape(lookup).into_iter().map(&mut form).collect();
    let multiplicity = forms.remove(0);
    Lookup::new(forms, multiplicity, lookup.kind, lookup.scope)
}

/// The term of a marked lookup with its constants and columns by position.
fn positions(t: &Term, constants: &[u32], columns: &[String]) -> Term {
    match t {
        // Added by `Builder::eval`. No marked constant is zero.
        Term::Const(0) => t.clone(),
        Term::Const(k) => {
            let at: Vec<usize> = (0..constants.len()).filter(|i| constants[*i] == *k).collect();
            assert_eq!(at.len(), 1, "{k} is not one constant of the lookup");
            Term::Input(format!("const {}", at[0]))
        }
        Term::Input(name) => match columns.iter().position(|c| c == name) {
            Some(i) => Term::Input(format!("col {i}")),
            None => t.clone(),
        },
        Term::Op(head, args) => {
            Term::Op(head, args.iter().map(|a| positions(a, constants, columns)).collect())
        }
    }
}

/// The term of a shape for the constants and columns of one lookup.
fn instance(t: &Term, constants: &[u32], columns: &[String]) -> Term {
    match t {
        Term::Const(_) => t.clone(),
        Term::Input(name) => match name.split_once(' ') {
            Some(("const", i)) => Term::Const(constants[i.parse::<usize>().unwrap()]),
            Some(("col", i)) => Term::Input(columns[i.parse::<usize>().unwrap()].clone()),
            _ => t.clone(),
        },
        Term::Op(head, args) => {
            Term::Op(head, args.iter().map(|a| instance(a, constants, columns)).collect())
        }
    }
}

fn value(t: &Term, input: &HashMap<String, EF>) -> EF {
    match t {
        Term::Const(k) => EF::from(F::from_u32(*k)),
        Term::Input(name) => input[name],
        Term::Op(head, args) => {
            let args: Vec<EF> = args.iter().map(|a| value(a, input)).collect();
            match (*head, args.as_slice()) {
                ("+", [x, y]) => *x + *y,
                ("-", [x, y]) => *x - *y,
                ("*", [x, y]) => *x * *y,
                ("-", [x]) => -*x,
                _ => unreachable!(),
            }
        }
    }
}

/// Compare the recorded terms with the native evaluation on a random row.
fn compare(lookup: &Lookup<F>, terms: &[Term], prep: usize, main: usize, rng: &mut Stream) {
    let mut input = HashMap::new();
    let mut row = |name: &str, n: usize| -> Vec<EF> {
        (0..n)
            .map(|i| {
                let x = rng.ext();
                input.insert(format!("{name} {i}"), x);
                x
            })
            .collect()
    };
    let prep = row("p", prep);
    let main = row("m", main);
    let betas = row("beta", lookup.values.len() + 1);
    let alpha = rng.ext();
    input.insert("alpha".to_string(), alpha);
    let (n, d) = lookup.eval::<EF, EF>(Some(&prep), &main, alpha, &betas);
    assert_eq!(value(&terms[0], &input), n, "the native numerator differs");
    assert_eq!(value(&terms[1], &input), d, "the native denominator differs");
}

/// A term over the short names of the Lean type. A left operand needs no parentheses.
fn lean(t: &Term) -> String {
    let atom = |t: &Term| match t {
        Term::Op(..) => format!("({})", lean(t)),
        _ => lean(t),
    };
    match t {
        Term::Const(k) => format!("n {k}"),
        Term::Input(name) if name == "alpha" => "a".to_string(),
        Term::Input(name) => {
            let (kind, i) = name.split_once(' ').unwrap();
            format!("{} {i}", &kind.replace("const", "k")[..1])
        }
        Term::Op("+", args) => format!("{} ∔ {}", lean(&args[0]), match &args[1] {
            Term::Op("+", _) => atom(&args[1]),
            other => lean(other),
        }),
        Term::Op("*", args) => format!("{} ⬝ {}", atom(&args[0]), atom(&args[1])),
        Term::Op(..) => panic!("unexpected operation in a fraction"),
    }
}

/// A sum as the list of its terms, from the first addition to the last.
fn sum(t: &Term) -> String {
    let (mut terms, mut t) = (vec![], t);
    while let Term::Op("+", args) = t {
        terms.push(lean(&args[1]));
        t = &args[0];
    }
    terms.push(lean(t));
    terms.reverse();
    format!("sum [{}]", terms.join(", "))
}

/// The operations of the equality table of `dim` seeds over numbered values: zero, one, the
/// seeds, then the results in order. Returns the operations and the entries of the table.
fn table(dim: usize) -> (Vec<(&'static str, usize, usize)>, Vec<usize>) {
    let mut b = Builder::<InnerConfig>::new(RecursionProgramType::Core);
    let seeds: Vec<E> = (0..dim).map(|_| b.uninit()).collect();
    let mut index: HashMap<Reg, usize> =
        seeds.iter().enumerate().map(|(i, x)| (Reg::E(x.idx), i + 2)).collect();
    let seeds: Vec<SymbolicExt<F, EF>> = seeds.iter().map(|x| (*x).into()).collect();
    let entries: Vec<E> =
        partial_lagrange_symbolic::<InnerConfig>(&seeds).into_iter().map(|x| b.eval(x)).collect();
    let mut ops = vec![];
    for op in &b.into_operations().vec {
        let (z, head, args) = decode(op);
        let args: Vec<usize> = args
            .iter()
            .map(|a| match a {
                Arg::R(x) => index[x],
                Arg::K(k) if *k == F::ZERO => 0,
                Arg::K(k) if *k == F::ONE => 1,
                Arg::K(k) => panic!("unexpected constant {k} in an equality table"),
            })
            .collect();
        let id = match (head, args.as_slice()) {
            ("imm", [x]) => *x,
            (_, [x, y]) => {
                let head = match head {
                    "+" => "add",
                    "-" => "sub",
                    "*" => "mul",
                    _ => unreachable!(),
                };
                ops.push((head, *x, *y));
                dim + 1 + ops.len()
            }
            _ => panic!("unexpected operation in an equality table"),
        };
        assert!(index.insert(z, id).is_none(), "a register is assigned twice");
    }
    (ops, entries.iter().map(|x| index[&Reg::E(x.idx)]).collect())
}

#[derive(Default)]
struct Shapes {
    terms: BTreeMap<Vec<usize>, Vec<Term>>,
    lengths: BTreeSet<usize>,
    count: usize,
}

impl Shapes {
    fn machine<C, A>(&mut self, chips: &[Chip<F, A>], stage: RecursionProgramType)
    where
        C: CircuitConfig<F = F, EF = EF>,
        A: MachineAir<F>,
    {
        for chip in chips {
            let (prep, main) = (BaseAir::<F>::preprocessed_width(chip), BaseAir::<F>::width(chip));
            let mut rng = Stream(main as u64 * 7_919 + 3);
            let deferred = chip.deferred_sends.iter().chain(&chip.deferred_receives);
            for lookup in chip.sends().iter().chain(chip.receives()).chain(deferred) {
                let terms = fraction::<C>(lookup, prep, main, stage);
                compare(lookup, &terms, prep, main, &mut rng);
                let expected = self.terms.entry(shape(lookup)).or_insert_with(|| {
                    let marked = marked(lookup);
                    let (ks, cs) = (constants(&marked), columns(&marked));
                    fraction::<C>(&marked, 0, cs.len(), stage)
                        .iter()
                        .map(|t| positions(t, &ks, &cs))
                        .collect()
                });
                let (ks, cs) = (constants(lookup), columns(lookup));
                let expected: Vec<Term> = expected.iter().map(|t| instance(t, &ks, &cs)).collect();
                assert_eq!(terms, expected, "a lookup of {} differs from its shape", chip.name());
                self.lengths.insert(lookup.values.len());
                self.count += 1;
            }
        }
    }
}

/// A lookup of the recursion machine with its columns and constants.
fn entry(lookup: &Lookup<F>, send: bool) -> String {
    assert!(!lookup.is_global());
    let form = |f: &VirtualPairCol<F>| {
        let weights: Vec<String> = f
            .column_weights()
            .iter()
            .map(|(c, w)| match c {
                PairCol::Preprocessed(i) => format!("(.prep {i}, {})", number(*w)),
                PairCol::Main(i) => format!("(.main {i}, {})", number(*w)),
            })
            .collect();
        format!("⟨{}, [{}]⟩", number(f.constant_term()), weights.join(", "))
    };
    format!(
        "⟨{send}, {}, {}, [{}]⟩",
        lookup.argument_index(),
        form(&lookup.multiplicity),
        lookup.values.iter().map(form).collect::<Vec<_>>().join(", ")
    )
}

fn main() {
    let core = MipsAir::<F>::machine(KoalaBearPoseidon2::default());
    let compress = RecursionAir::<F, 3>::compress_machine(KoalaBearPoseidon2::default());
    let wrap = RecursionAir::<F, 9>::wrap_machine(KoalaBearPoseidon2Outer::default());
    let mut shapes = Shapes::default();
    shapes.machine::<InnerConfig, _>(core.chips(), RecursionProgramType::Core);
    let in_core = shapes.count;
    shapes.machine::<InnerConfig, _>(compress.chips(), RecursionProgramType::Compress);
    shapes.machine::<OuterConfig, _>(wrap.chips(), RecursionProgramType::Wrap);

    let mut out = String::from("-- @Lookups\n");
    writeln!(
        out,
        "set_option maxRecDepth 100000 in\n\
         /-- Numbers of columns of the multiplicity and of each value, with the numerator and\n\
         the denominator that the recursive verifier computes for a lookup of this shape. -/\n\
         def shapes : List (List Nat × Term × Term) := ["
    )
    .unwrap();
    let rows: Vec<String> = shapes
        .terms
        .iter()
        .map(|(s, t)| format!("  ({s:?},\n    {},\n    {})", lean(&t[0]), sum(&t[1])))
        .collect();
    writeln!(out, "{}]\n", rows.join(",\n")).unwrap();

    // A table holds the kind and the values.
    let dims = shapes.lengths.iter().map(|n| (n + 1).next_power_of_two().trailing_zeros());
    let longest = dims.max().unwrap() as usize;
    writeln!(
        out,
        "/-- Operations and entries of the equality table that the recursive verifier computes\n\
         from no seeds, one seed and so on. Values are numbered: zero, one, the seeds and the\n\
         results in order. -/\n\
         def tables : List (List Step × List Nat) := ["
    )
    .unwrap();
    let rows: Vec<String> = (0..=longest)
        .map(|dim| {
            let (ops, entries) = table(dim);
            let ops: Vec<String> = ops.iter().map(|(h, x, y)| format!(".{h} {x} {y}")).collect();
            let ops: Vec<String> = ops.chunks(8).map(|c| c.join(", ")).collect();
            format!("  ([{}],\n    {entries:?})", ops.join(",\n    "))
        })
        .collect();
    writeln!(out, "{}]\n", rows.join(",\n")).unwrap();

    writeln!(out, "/-- Lookups of each recursion chip, the sent ones first. -/").unwrap();
    writeln!(out, "def chipLookups : ChipName → List (Lookup Col)").unwrap();
    for chip in compress.chips() {
        let sent = chip.sends().iter().map(|l| entry(l, true));
        let rows: Vec<String> = sent.chain(chip.receives().iter().map(|l| entry(l, false))).collect();
        let name = chip.name();
        let name = if name.starts_with("Poseidon2Wide") { "Poseidon2Wide" } else { &name };
        let name = name[..1].to_lowercase() + &name[1..];
        writeln!(out, "  | .{name} => [\n    {}]", rows.join(",\n    ")).unwrap();
    }
    print!("{out}");
    eprintln!(
        "PASS the recursive terms of {} lookups of the core machine and {} of the recursion \
         machines are those of their {} shapes, and agree with the native evaluation on a random \
         row",
        in_core,
        shapes.count - in_core,
        shapes.terms.len()
    );
}
