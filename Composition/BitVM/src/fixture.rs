// Included inside the upstream transaction_graph_invariants test crate.
#[test]
fn settlement_vectors() {
    use bitcoin::hashes::Hash;
    use bitvm_gc::transactions::base::BaseTransaction;
    let mut rows = vec![];
    for graph in graphs() {
        let data = build_graph_data(&graph).unwrap();
        let take2 = graph.take2.finalize();
        assert_eq!(take2.compute_txid().to_byte_array(), data.take2_txid);
        rows.push((data, bitcoin::consensus::serialize(&take2)));
    }
    std::fs::write(
        std::env::var("SETTLEMENT_VECTORS").unwrap(),
        serde_json::to_vec(&rows).unwrap(),
    )
    .unwrap();
}
