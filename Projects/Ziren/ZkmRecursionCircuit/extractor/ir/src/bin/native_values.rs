//! Translate the functions of the pinned native verifier that compute observed values:
//! the coefficients of a round of the jagged reduction, the value of that round at the
//! sample, and the height of a chip with the bits that the verifier requires for it.
//! Only the listed expression forms are translated. Every other form stops the program.
use quote::ToTokens;
use std::{env, fs, path::Path};
use syn::{visit::Visit, BinOp, Block, Expr, Lit, Pat, Stmt, UnOp};

fn text(tokens: impl ToTokens) -> String {
    tokens.to_token_stream().to_string().split_whitespace().collect()
}

struct Functions<'a>(&'a str, Vec<&'a syn::ItemFn>);

impl<'a> Visit<'a> for Functions<'a> {
    fn visit_item_fn(&mut self, f: &'a syn::ItemFn) {
        if f.sig.ident == self.0 {
            self.1.push(f);
        }
    }
    fn visit_item_mod(&mut self, m: &'a syn::ItemMod) {
        if !m.attrs.iter().any(|a| text(a) == "#[cfg(test)]") {
            syn::visit::visit_item_mod(self, m);
        }
    }
}

fn function<'a>(file: &'a syn::File, name: &'a str) -> &'a syn::ItemFn {
    let mut found = Functions(name, vec![]);
    found.visit_file(file);
    let [f] = found.1[..] else { panic!("native values: expected one function {name}") };
    f
}

fn fail<T>(what: impl ToTokens) -> T {
    panic!("native values: unexpected form {}", text(what))
}

fn literal(e: &Expr) -> Option<u64> {
    match e {
        Expr::Lit(l) => match &l.lit {
            Lit::Int(n) => n.base10_parse().ok(),
            _ => None,
        },
        _ => None,
    }
}

/// An expression over field elements and natural numbers, fully parenthesized.
fn term(e: &Expr) -> String {
    if let Some(n) = literal(e) {
        return n.to_string();
    }
    match e {
        Expr::Paren(p) => term(&p.expr),
        Expr::Path(_) => match text(e).as_str() {
            "InnerChallenge::ONE" | "EF::ONE" => "1".into(),
            "InnerChallenge::ZERO" | "EF::ZERO" => "0".into(),
            name if name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') => name.into(),
            _ => fail(e),
        },
        Expr::Unary(u) if matches!(u.op, UnOp::Neg(_)) => format!("(-{})", term(&u.expr)),
        Expr::Binary(b) => {
            let op = match b.op {
                BinOp::Add(_) => "+",
                BinOp::Sub(_) => "-",
                BinOp::Mul(_) => "*",
                BinOp::Shr(_) => ">>>",
                BinOp::BitAnd(_) => "&&&",
                BinOp::Lt(_) => "<",
                BinOp::Eq(_) => "=",
                _ => fail(e),
            };
            format!("({} {op} {})", term(&b.left), term(&b.right))
        }
        Expr::Index(i) => {
            let Some(n) = literal(&i.index) else { fail(e) };
            format!("{}{n}", term(&i.expr))
        }
        Expr::MethodCall(c) if c.method == "inverse" && c.args.is_empty() => {
            format!("({})⁻¹", term(&c.receiver))
        }
        Expr::Call(c) if text(&c.func) == "InnerChallenge::from_u8" && c.args.len() == 1 => {
            term(&c.args[0])
        }
        // The width of a machine word on the 64-bit host.
        Expr::Cast(c) if text(c) == "usize::BITSasusize" => "64".into(),
        Expr::If(i) => {
            let Some((_, other)) = &i.else_branch else { fail(e) };
            let Expr::Block(other) = &**other else { fail(e) };
            format!("(if {} then {} else {})", term(&i.cond), value(&i.then_branch), value(&other.block))
        }
        _ => fail(e),
    }
}

/// A block that is one expression.
fn value(b: &Block) -> String {
    match &b.stmts[..] {
        [Stmt::Expr(e, None)] => term(e),
        _ => fail(b),
    }
}

/// `let name = value;` as a line of Lean, with the type of all bindings of the function.
fn binding(s: &Stmt, ty: &str) -> String {
    let Stmt::Local(l) = s else { fail(s) };
    let (Pat::Ident(name), Some(init)) = (&l.pat, &l.init) else { fail(s) };
    if init.diverge.is_some() || name.mutability.is_some() {
        fail(s)
    }
    format!("  let {} : {ty} := {}\n", name.ident, term(&init.expr))
}

fn parameters(f: &syn::ItemFn) -> Vec<String> {
    f.sig.inputs.iter().map(text).collect()
}

fn same(found: Vec<String>, expected: &[&str], place: &str) {
    assert!(found == expected, "native values: changed parameters of {place}");
}

/// `observe_round_poly_evals`: bindings and then one observation for each coefficient.
fn coefficients(f: &syn::ItemFn) -> String {
    same(
        parameters(f),
        &["challenger:&mutC", "evals:[InnerChallenge;3]"],
        "observe_round_poly_evals",
    );
    let (first, rest) = f.block.stmts.split_first().unwrap();
    assert!(text(first) == "let[p0,p1,p2]=evals;", "native values: changed evaluations");
    let mut out = String::new();
    let mut observed = vec![];
    for s in rest {
        if let Stmt::Expr(Expr::MethodCall(c), Some(_)) = s {
            assert!(
                text(&c.receiver) == "challenger" && c.method == "observe_algebra_element" && c.args.len() == 1,
                "native values: changed observation"
            );
            observed.push(term(&c.args[0]));
        } else {
            assert!(observed.is_empty(), "native values: a binding after an observation");
            out += &binding(s, "E");
        }
    }
    format!("{out}  [{}]\n", observed.join(", "))
}

/// A function that binds values and returns the last expression.
fn body(f: &syn::ItemFn) -> String {
    let (last, rest) = f.block.stmts.split_last().unwrap();
    let Stmt::Expr(e, None) = last else { fail(last) };
    rest.iter().map(|s| binding(s, "E")).collect::<String>() + &format!("  {}\n", term(e))
}

/// `height_bits`: one element for each position.
fn bits(f: &syn::ItemFn) -> String {
    same(parameters(f), &["height:usize", "bit_len:usize"], "height_bits");
    let [Stmt::Expr(Expr::MethodCall(collect), None)] = &f.block.stmts[..] else { fail(&f.block) };
    let Expr::MethodCall(map) = &*collect.receiver else { fail(collect) };
    assert!(
        collect.method == "collect" && map.method == "map" && text(&map.receiver) == "(0..bit_len)",
        "native values: changed positions of the height bits"
    );
    let Expr::Closure(c) = &map.args[0] else { fail(map) };
    assert!(c.inputs.len() == 1 && text(&c.inputs) == "i", "native values: changed position");
    let Expr::Block(b) = &*c.body else { fail(&c.body) };
    let (last, rest) = b.block.stmts.split_last().unwrap();
    let Stmt::Expr(e, None) = last else { fail(last) };
    let lines: String = rest.iter().map(|s| format!("  {}", binding(s, "Nat"))).collect();
    format!("  (List.range bit_len).map fun i =>\n{lines}    {}\n", term(e))
}

/// The two places that read the height of a chip: the observation and the comparison.
fn heights(source: &str) {
    let packed: String = source.split_whitespace().collect();
    for form in [
        "lethproof.chip_heights.get(name.as_str()).copied().unwrap_or(0);challenger.observe(Val::<SC>::from_u64(hasu64));",
        "lethproof.chip_heights.get(name.as_str()).copied().unwrap_or(0);ifh>1usize<<self.max_log_row_count{returnErr(",
        "letexpected=height_bits::<Challenge<SC>>(h,self.max_log_row_count+1);\
         ifopening.quotient.first().map(|v|v.as_slice())!=Some(expected.as_slice()){returnErr(",
    ] {
        let form = form.replace("lethproof", "leth=proof");
        assert!(packed.matches(&form).count() == 1, "native values: changed use of the heights at {form}");
    }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let [_, dir] = &args[..] else { panic!("native values: expected the source directory of the proof system") };
    let read = |name: &str| {
        fs::read_to_string(Path::new(dir).join(name))
            .unwrap_or_else(|_| panic!("native values: unreadable {name}"))
    };
    let parse = |source: &str| syn::parse_file(source).expect("native values: invalid Rust");
    let (shard, reduction) = (read("shard_level/verifier.rs"), read("jagged_sumcheck.rs"));
    heights(&shard);
    let (shard, reduction) = (parse(&shard), parse(&reduction));
    let round = function(&reduction, "jagged_eval_round_poly");
    same(parameters(round), &["p:[InnerChallenge;3]", "x:InnerChallenge"], "jagged_eval_round_poly");
    print!(
        "-- Generated from the pinned native verifier by native_values.rs.
module

public import Mathlib.Algebra.Field.Basic

@[expose] public section
namespace zkm_pcs.shard_level

/-- The elements that `observe_round_poly_evals` sends to the challenger for a round of the
jagged reduction, from the values of its polynomial at zero, one and two. -/
def observedRound {{E : Type}} [Field E] (p0 p1 p2 : E) : List E :=
{}
/-- `jagged_eval_round_poly`: the value of the round polynomial at the sample. -/
def roundValue {{E : Type}} [Field E] (p0 p1 p2 x : E) : E :=
{}
/-- `height_bits`, which the opened degree of a chip must equal. -/
def heightBits {{F : Type}} [Field F] (height bit_len : Nat) : List F :=
{}
end zkm_pcs.shard_level
",
        coefficients(function(&reduction, "observe_round_poly_evals")),
        body(round),
        bits(function(&shard, "height_bits")),
    );
}
