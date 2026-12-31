// Included inside the upstream transaction_graph_invariants test crate.
#[test]
fn settlement_vectors() {
    use bitcoin::hashes::Hash;
    use bitvm_gc::transactions::base::BaseTransaction;
    let mut rows = vec![];
    let mut happy = vec![];
    for graph in graphs() {
        let data = build_graph_data(&graph).unwrap();
        let take2 = graph.take2.finalize();
        assert_eq!(take2.compute_txid().to_byte_array(), data.take2_txid);
        let take1 = graph.take1.finalize();
        assert_eq!(take1.compute_txid().to_byte_array(), data.take1_txid);
        // The Lean projection assigns connector A's delay to input 1 only.
        assert_eq!(take1.version.0, 2);
        for (i, input) in take1.input.iter().enumerate() {
            let delay = graph.parameters.timelock_config.connector_a;
            assert_eq!(input.sequence.0, if i == 1 { delay } else { u32::MAX });
        }
        happy.push(bitcoin::consensus::serialize(&take1));
        rows.push((data, bitcoin::consensus::serialize(&take2)));
    }
    std::fs::write(
        std::env::var("SETTLEMENT_TAKE1_VECTORS").unwrap(),
        serde_json::to_vec(&happy).unwrap(),
    )
    .unwrap();
    std::fs::write(
        std::env::var("SETTLEMENT_VECTORS").unwrap(),
        serde_json::to_vec(&rows).unwrap(),
    )
    .unwrap();
}
