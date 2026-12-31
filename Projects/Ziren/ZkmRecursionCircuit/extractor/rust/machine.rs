// Additional probes for the full extraction run.
mod area;
mod binding;
mod bounds;
mod branch;
mod duplex;
mod encoding;
mod fold;
mod keys;
mod leaves;
mod logup;
mod prefix;
mod programs;
mod query;
mod query_rounds;
mod reduction;
mod shard;
mod skip;
mod stack;
mod sumcheck;
mod top;
mod whir;
mod zero;

pub fn run() {
    emit_callers();
    fold::run();
    keys::run();
    programs::run();
    shard::run();
    binding::run();
    reduction::run();
    bounds::run();
    sumcheck::run();
    duplex::run();
    logup::run();
    top::run();
    leaves::run();
    skip::run();
    zero::run();
    bounds::heights();
    area::run();
    prefix::run();
    branch::run();
    stack::run();
    whir::run();
    encoding::run();
    query::run();
    query_rounds::run();
}

pub(crate) fn observe(id: u32) {
    programs::observe(id);
}
