pub(super) fn run() {
    println!("-- BRANCH MODULE");
    for row in crate::jagged_eval_primitives::TRANSITIONS {
        let cells = row.map(|x| x.map_or("-".to_string(), |v| v.to_string()));
        println!("{}", cells.join(" "));
    }
}
