//! Compiled into a temporary copy of the recursion circuit. It records the registers that the
//! shard verifier reads in its equations: the openings, the prover messages and the samples.
//! The records are hints. The equations that Lean checks are about the operations.
use std::cell::RefCell;

use zkm_recursion_compiler::ir::{Ext, Felt};

thread_local! {
    static LOG: RefCell<Vec<String>> = const { RefCell::new(vec![]) };
}

pub fn push(line: String) {
    LOG.with(|log| log.borrow_mut().push(line));
}

pub fn take() -> Vec<String> {
    LOG.with(|log| std::mem::take(&mut *log.borrow_mut()))
}

pub fn name(tag: &str, text: &str) {
    push(format!("{tag} {text}"));
}

pub fn exts<'a, F: 'a, EF: 'a>(tag: &str, xs: impl IntoIterator<Item = &'a Ext<F, EF>>) {
    let xs: Vec<String> = xs.into_iter().map(|x| x.idx.to_string()).collect();
    push(format!("{tag} {}", xs.join(" ")).trim_end().to_string());
}

pub fn felts<'a, F: 'a>(tag: &str, xs: impl IntoIterator<Item = &'a Felt<F>>) {
    let xs: Vec<String> = xs.into_iter().map(|x| x.idx.to_string()).collect();
    push(format!("{tag} {}", xs.join(" ")).trim_end().to_string());
}

pub fn flags(tag: &str, xs: &[bool]) {
    let xs: Vec<&str> = xs.iter().map(|x| if *x { "1" } else { "0" }).collect();
    push(format!("{tag} {}", xs.join(" ")).trim_end().to_string());
}
