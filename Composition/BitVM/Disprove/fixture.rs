// Included next to fixture.rs inside the upstream transaction_graph_invariants test crate.
/// Unsigned consensus bytes. The txid does not depend on the witnesses.
fn bare(mut tx: Transaction) -> String {
    tx.input.iter_mut().for_each(|input| input.witness.clear());
    bitcoin::consensus::encode::serialize_hex(&tx)
}

/// The output scripts carry a reward address chosen by the broadcaster.
fn reward(address: [u8; 20]) -> bitcoin::TxOut {
    bitcoin::TxOut {
        value: bitcoin::Amount::ZERO,
        script_pubkey: goat::scripts::generate_opreturn_script(address.to_vec()),
    }
}

fn funding(byte: u8) -> bitcoin::TxIn {
    bitcoin::TxIn {
        previous_output: OutPoint {
            txid: bitcoin::Txid::from_byte_array([byte; 32]),
            vout: 5,
        },
        ..Default::default()
    }
}

/// Presign one graph with the single committee key of the upstream parameters.
fn presigned(network: Network, watchtowers: usize, verifiers: usize) -> BitvmGcGraph {
    use bitcoin::{
        key::Keypair,
        secp256k1::{SECP256K1, SecretKey},
    };
    use bitvm_lib::{committee::*, operator::*};
    let mut graph =
        generate_bitvm_graph(graph_parameters(network, watchtowers, verifiers)).unwrap();
    let mut seed = [0u8; 32];
    seed[28..].copy_from_slice(&1u32.to_be_bytes());
    let keypair = Keypair::from_secret_key(SECP256K1, &SecretKey::from_slice(&seed).unwrap());
    operator_pre_sign(keypair, &mut graph).unwrap();
    let (public, secret, _) =
        generate_nonce_from_seed("seed".into(), 0, keypair, watchtowers, verifiers);
    let nonces = nonces_aggregation(std::slice::from_ref(&public)).unwrap();
    let partial = committee_pre_sign(keypair, secret, nonces.clone(), &mut graph).unwrap();
    let sigs = signature_aggregation(&vec![partial], &nonces, &graph).unwrap();
    push_committee_pre_signatures(&mut graph, &sigs).unwrap();
    graph
}

#[test]
fn settlement_disputes() {
    use bitvm_gc::verifier::*;
    let mut rows = vec![];
    for network in NETWORKS {
        for (watchtowers, verifiers) in [(1, 1), (2, 2)] {
            let graph = presigned(network, watchtowers, verifiers);
            let to = graph.parameters.operator_receive_address.clone();
            // The challenger adds a funding input and names a reward address.
            let (mut challenge, _) = export_challenge_tx(&graph).unwrap();
            challenge.output.push(reward([0xc1; 20]));
            challenge.input.push(funding(4));
            let mut disputes = vec![];
            for i in 0..verifiers {
                disputes.push((0, i, build_disprove_tx(&graph, i, Some([0xd1; 20])).unwrap()));
            }
            let (mut quick, _) = build_quick_challenge_tx(&graph, to.clone(), 1.0).unwrap();
            quick.output.insert(0, reward([0xd1; 20]));
            disputes.push((1, 0, quick));
            let (incomplete, _) =
                build_challenge_incomplete_kickoff_tx(&graph, to, 1.0).unwrap();
            disputes.push((2, 0, incomplete));
            // The node funds PubinDisprove with further inputs and an OP_RETURN.
            let pubin = build_pubin_disprove_txin(&graph, vec![]).unwrap();
            disputes.push((
                3,
                0,
                Transaction {
                    version: bitcoin::transaction::Version(2),
                    lock_time: bitcoin::absolute::LockTime::ZERO,
                    input: vec![pubin, funding(6)],
                    output: vec![goat::scripts::p2a_output(), reward([0; 20])],
                },
            ));
            for (i, nack) in graph.operator_challenge_nacks.iter().enumerate() {
                disputes.push((4, i, nack.finalize()));
            }
            disputes.push((5, 0, graph.operator_commit_timeout.finalize()));
            // Another graph of the same instance starts from another PreKickoff.
            let mut parameters = graph_parameters(network, watchtowers, verifiers);
            parameters.graph_id = uuid::Uuid::from_u128(3);
            let current = &mut parameters.prekickoff_parameters.cur_prekickoff_txn;
            current.tx_mut().input[0].previous_output.vout = 1;
            let twin = generate_bitvm_graph(parameters).unwrap();
            assert_eq!(twin.pegin.finalize(), graph.pegin.finalize());
            assert_ne!(twin.kickoff.finalize(), graph.kickoff.finalize());
            let disputes: Vec<_> =
                disputes.into_iter().map(|(kind, i, tx)| (kind, i, bare(tx))).collect();
            rows.push(serde_json::json!({
                "pegin": bare(graph.pegin.finalize()),
                "kickoff": bare(graph.kickoff.finalize()),
                "challenge": bare(challenge),
                "disputes": disputes,
                "twin": build_graph_data(&twin).unwrap(),
                "twin_kickoff": bare(twin.kickoff.finalize()),
                "twin_take1": bare(twin.take1.finalize()),
            }));
        }
    }
    std::fs::write(
        std::env::var("SETTLEMENT_DISPUTE_VECTORS").unwrap(),
        serde_json::to_vec(&rows).unwrap(),
    )
    .unwrap();
}
