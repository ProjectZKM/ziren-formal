//! Compiled into a temporary copy of the recursion circuit. It records which chip the shard
//! verifier observes, which lookups it evaluates and which constraints it folds.
use std::cell::RefCell;

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Event {
    /// The prologue observes the height and the name of a chip.
    Observe(String),
    /// A leaf evaluates a lookup of a chip: sent or received, its kind and its length.
    Lookup(String, bool, usize, usize),
    /// A fold of a chip on the zero row or on the opened row, with its number of constraints.
    Fold(String, bool, usize),
}

thread_local! {
    static LOG: RefCell<Vec<Event>> = const { RefCell::new(vec![]) };
}

pub fn push(event: Event) {
    LOG.with(|log| log.borrow_mut().push(event));
}

pub fn constraint() {
    LOG.with(|log| match log.borrow_mut().last_mut() {
        Some(Event::Fold(_, _, n)) => *n += 1,
        other => panic!("a constraint outside a fold, after {other:?}"),
    });
}

pub fn take() -> Vec<Event> {
    LOG.with(|log| std::mem::take(&mut *log.borrow_mut()))
}
