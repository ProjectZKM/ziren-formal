//! Translate the two indexed contribution loops in RecursiveStackedWhirVerifier::verify.
//! Only the exhibited straight-line subset is accepted. Preserve operand, traversal,
//! and term order, and reject extra effects on the recognized state.
use std::{env, fs};
use syn::{parse_quote, visit::Visit, BinOp, Expr, Item, Pat, Stmt};

fn binary(e: &Expr, value: &Expr) -> String {
    if e == value {
        "z.1".into()
    } else if *e == parse_quote!(cc) || *e == parse_quote!(SymbolicExt::from(cc)) {
        "s.coeff".into()
    } else if *e == parse_quote!(round_batch) {
        "rho".into()
    } else if let Expr::Binary(b) = e {
        let op = match b.op {
            BinOp::Mul(_) => "*",
            BinOp::Add(_) => "+",
            BinOp::Sub(_) => "-",
            _ => panic!("unsupported WHIR operation"),
        };
        format!(
            "({} {op} {})",
            binary(&b.left, value),
            binary(&b.right, value)
        )
    } else {
        panic!("unsupported WHIR operand")
    }
}

fn step(stmt: &Stmt) -> (&'static str, String) {
    let Stmt::Expr(Expr::ForLoop(f), None) = stmt else {
        panic!("missing contribution loop")
    };
    assert!(f.attrs.is_empty() && f.label.is_none());
    let (name, pat, value): (_, Pat, Expr) =
        if *f.expr == parse_quote!(ood_answers.iter().zip(ood_points)) {
            ("ood", parse_quote!((ans, pt)), parse_quote!(*ans))
        } else {
            assert!(*f.expr == parse_quote!(stir_pairs));
            ("stir", parse_quote!((v, pt)), parse_quote!(v))
        };
    assert!(*f.pat == pat);
    let [Stmt::Expr(Expr::Binary(add), Some(_)), Stmt::Expr(Expr::MethodCall(push), Some(_)), Stmt::Expr(Expr::Assign(assign), Some(_))] =
        &f.body.stmts[..]
    else {
        panic!("unexpected WHIR state transitions")
    };
    assert!(matches!(add.op, BinOp::AddAssign(_)) && *add.left == parse_quote!(claim_add));
    assert!(
        *push.receiver == parse_quote!(constraints)
            && push.method == "push"
            && push.args.len() == 1
    );
    let Expr::Struct(term) = &push.args[0] else {
        panic!("missing WHIR term")
    };
    let basis = if term.path == parse_quote!(TerminalConstraint::Lagrange) {
        "lagrange"
    } else {
        assert!(term.path == parse_quote!(TerminalConstraint::Monomial));
        "monomial"
    };
    assert!(term.rest.is_none() && term.fields.len() == 3);
    assert!(term.fields[0] == parse_quote!(point: pt) && term.fields[2] == parse_quote!(vars: rem));
    assert!(term.fields[1].member == parse_quote!(coeff));
    let Expr::MethodCall(eval) = &*assign.right else {
        panic!("missing WHIR update")
    };
    assert!(
        *assign.left == parse_quote!(cc)
            && *eval.receiver == parse_quote!(builder)
            && eval.method == "eval"
            && eval.args.len() == 1
    );
    let update = binary(&add.right, &value);
    let weight = binary(&term.fields[1].expr, &value);
    let next = binary(&eval.args[0], &value);
    (name, format!("def {name}Step (n : Nat) (rho : E) (s : MixState E) (z : E × List E) : MixState E :=\n  ⟨s.claim + {update}, {next}, s.terms ++ [⟨.{basis}, z.2, {weight}, n⟩]⟩\n"))
}

#[derive(Default)]
struct Extract(Vec<(&'static str, String)>);

impl<'a> Visit<'a> for Extract {
    fn visit_block(&mut self, b: &'a syn::Block) {
        let start: Stmt = parse_quote!(let round_batch = challenger.sample_ext(builder););
        for (i, stmt) in b.stmts.iter().enumerate() {
            if *stmt != start {
                continue;
            }
            let [seed, initial, first, second, commit, domain, stage] = &b.stmts[i + 1..] else {
                panic!("unexpected post-query block")
            };
            assert!(*seed == parse_quote!(let mut cc = round_batch;));
            assert!(
                *initial
                    == parse_quote!(let mut claim_add = SymbolicExt::<C::F, C::EF>::from(claim);)
            );
            assert!(*commit == parse_quote!(claim = builder.eval(claim_add);));
            assert!(
                *domain
                    == parse_quote!(prev_domain_log = (rem - self.config.round_parameters[r + 1].folding_factor) + round_cfg.log_inv_rate;)
            );
            assert!(*stage == parse_quote!(prev_round0 = false;));
            self.0.push(step(first));
            self.0.push(step(second));
        }
        syn::visit::visit_block(self, b)
    }
}

fn extract(source: &str) -> String {
    let file = syn::parse_file(source).unwrap();
    let mut steps = Extract::default();
    for item in file.items {
        if let Item::Impl(imp) = item {
            if *imp.self_ty != parse_quote!(RecursiveStackedWhirVerifier<HVOuter>)
                || imp.trait_.is_some()
            {
                continue;
            }
            for method in imp.items {
                if let syn::ImplItem::Fn(f) = method {
                    if f.sig.ident == "verify" {
                        steps.visit_block(&f.block);
                    }
                }
            }
        }
    }
    let [(first, a), (second, b)] = &steps.0[..] else {
        panic!("missing or ambiguous WHIR mixing loops")
    };
    assert_ne!(first, second);
    format!(
        "-- Generated from the pinned WHIR round loops by whir_mix.rs.
module

public import Projects.Ziren.ZkmRecursionCircuit.Spec.Mixing

@[expose] public section
namespace zkm_recursion_circuit.whir
open Spec.Ziren.Whir
variable {{E : Type}} [Field E]

{a}
{b}
def mix (n : Nat) (rho claim : E) (terms : List (Term E))
    (ood stir : List (E × List E)) : MixState E :=
  let s := {first}.foldl ({first}Step n rho) ⟨claim, rho, terms⟩
  {second}.foldl ({second}Step n rho) s

end zkm_recursion_circuit.whir\n"
    )
}

fn main() {
    let input = fs::read_to_string(env::args().nth(1).unwrap()).unwrap();
    print!("{}", extract(&input));
}
