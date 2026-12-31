use alloy_primitives::{hex, Bytes, FixedBytes, U256};
use alloy_sol_types::SolCall;
use bitcoin::{hashes::Hash, Transaction};
use serde::{Deserialize, Serialize};
include!(concat!(env!("OUT_DIR"), "/client.rs"));

fn main() {
    let source = std::env::args().nth(1).unwrap();
    match source.as_str() {
        "--origin" => return println!("{}", include_str!(concat!(env!("OUT_DIR"), "/origin.rs"))),
        "--roles" => return println!("{}", include_str!(concat!(env!("OUT_DIR"), "/roles.txt"))),
        _ => (),
    }
    let rows: Vec<(GraphData, Vec<u8>)> =
        serde_json::from_slice(&std::fs::read(source).unwrap()).unwrap();
    // A second fixture file selects the happy path for the same graphs.
    let Some(happy) = std::env::args().nth(2) else {
        for (data, bytes) in rows {
            let parents = [
                (data.pegin_txid, 0),
                (data.prover_assert_txid, data.verifier_assert_txids.len()),
                (
                    data.watchtower_challenge_init_txid,
                    2 * data.watchtower_challenge_timeout_txids.len() + 1,
                ),
                (data.kickoff_txid, 3),
            ];
            let (take, proof) = settle(&bytes, data.take2_txid, &parents);
            let call = IGateway::finishWithdrawUnhappyPathCall {
                graphId: FixedBytes::from([7; 16]),
                rawTake2Tx: take,
                take2Proof: (&proof).into(),
            };
            report(data, call.abi_encode());
        }
        return;
    };
    let txs: Vec<Vec<u8>> = serde_json::from_slice(&std::fs::read(happy).unwrap()).unwrap();
    assert_eq!(rows.len(), txs.len());
    for ((data, _), bytes) in rows.into_iter().zip(txs) {
        let parents = [
            (data.pegin_txid, 0),
            (data.kickoff_txid, 0),
            (data.kickoff_txid, 1),
            (data.kickoff_txid, 2),
            (data.kickoff_txid, 3),
        ];
        let (take, proof) = settle(&bytes, data.take1_txid, &parents);
        let call = IGateway::finishWithdrawHappyPathCall {
            graphId: FixedBytes::from([7; 16]),
            rawTake1Tx: take,
            take1Proof: (&proof).into(),
        };
        report(data, call.abi_encode());
    }
}

/// Check the transaction against the posted data and convert it with the client code.
fn settle(
    bytes: &[u8],
    txid: [u8; 32],
    parents: &[([u8; 32], usize)],
) -> (IGateway::BitcoinTx, BitcoinTxProof) {
    let tx: Transaction = bitcoin::consensus::deserialize(bytes).unwrap();
    assert_eq!(tx.compute_txid().to_byte_array(), txid);
    assert_eq!(tx.input.len(), parents.len());
    for (input, (parent, slot)) in tx.input.iter().zip(parents) {
        assert_eq!(input.previous_output.txid.to_byte_array(), *parent);
        assert_eq!(input.previous_output.vout as usize, *slot);
    }
    let wire = tx_reconstruct(&tx);
    assert_eq!(wire.lock_time, 0);
    let take = IGateway::BitcoinTx::from(&wire);
    let raw = [
        &take.version[..],
        &take.inputVector,
        &take.outputVector,
        &take.locktime[..],
    ]
    .concat();
    assert_eq!(
        bitcoin::hashes::sha256d::Hash::hash(&raw).to_byte_array(),
        txid
    );
    // The upstream fixtures are unsigned. Compare the entire serialization too.
    assert_eq!(raw, bytes);
    let mut header = vec![0; 80];
    header[36..68].copy_from_slice(&txid);
    let proof = BitcoinTxProof {
        raw_header: header,
        height: 42,
        proof: vec![],
        index: 0,
    };
    (take, proof)
}

fn report(data: GraphData, call: Vec<u8>) {
    let encoded = IGateway::postGraphDataCall {
        instanceId: FixedBytes::from([1; 16]),
        graphId: FixedBytes::from([7; 16]),
        graphData: data.into(),
        committeeSigs: vec![],
    }
    .abi_encode();
    println!("{} {}", hex::encode(encoded), hex::encode(call));
}
