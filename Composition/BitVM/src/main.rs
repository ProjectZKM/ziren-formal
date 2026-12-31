#![allow(non_snake_case)]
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
    // Three fixture files select the calls that open, share and dispute the graphs.
    if let Some(path) = std::env::args().nth(3) {
        let happy = std::env::args().nth(2).unwrap();
        let happy: Vec<Vec<u8>> = serde_json::from_slice(&std::fs::read(happy).unwrap()).unwrap();
        let disputes: Vec<Row> = serde_json::from_slice(&std::fs::read(path).unwrap()).unwrap();
        assert!(rows.len() == happy.len() && rows.len() == disputes.len());
        for ((row, take1), dispute) in rows.into_iter().zip(happy).zip(disputes) {
            println!("{}", dispute.calls(row, &take1).join(" "));
        }
        return;
    }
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

/// Transactions of one graph and of a second graph on the same peg-in.
#[derive(Deserialize)]
struct Row {
    pegin: String,
    kickoff: String,
    challenge: String,
    disputes: Vec<(u8, u64, String)>,
    twin: GraphData,
    twin_kickoff: String,
    twin_take1: String,
}

/// Convert with the client code. Each transaction has its own single-leaf block.
fn wire(bytes: &[u8]) -> (IGateway::BitcoinTx, IGateway::BitcoinTxProof) {
    let tx: Transaction = bitcoin::consensus::deserialize(bytes).unwrap();
    let txid = tx.compute_txid().to_byte_array();
    let mut raw_header = vec![0; 80];
    raw_header[36..68].copy_from_slice(&txid);
    let proof = BitcoinTxProof {
        raw_header,
        height: 1000 + u64::from(u16::from_le_bytes([txid[0], txid[1]])),
        proof: vec![],
        index: 0,
    };
    (
        IGateway::BitcoinTx::from(&tx_reconstruct(&tx)),
        (&proof).into(),
    )
}

fn post(graph: u8, data: GraphData) -> Vec<u8> {
    IGateway::postGraphDataCall {
        instanceId: FixedBytes::from(1u128.to_be_bytes()),
        graphId: FixedBytes::from([graph; 16]),
        graphData: data.into(),
        committeeSigs: vec![],
    }
    .abi_encode()
}

fn proceed(graph: u8, bytes: &[u8]) -> Vec<u8> {
    let (rawKickoffTx, kickoffProof) = wire(bytes);
    let graphId = FixedBytes::from([graph; 16]);
    IGateway::proceedWithdrawCall {
        graphId,
        rawKickoffTx,
        kickoffProof,
    }
    .abi_encode()
}

fn take(graph: u8, bytes: &[u8]) -> Vec<u8> {
    let (rawTake1Tx, take1Proof) = wire(bytes);
    let graphId = FixedBytes::from([graph; 16]);
    IGateway::finishWithdrawHappyPathCall {
        graphId,
        rawTake1Tx,
        take1Proof,
    }
    .abi_encode()
}

impl Row {
    fn calls(self, (data, take2): (GraphData, Vec<u8>), take1: &[u8]) -> Vec<String> {
        let bytes = |s: &String| hex::decode(s).unwrap();
        let (rawPeginTx, peginProof) = wire(&bytes(&self.pegin));
        let pegin = IGateway::postPeginDataCall {
            instanceId: FixedBytes::from(1u128.to_be_bytes()),
            rawPeginTx,
            peginProof,
            committeeSigs: vec![],
        };
        let (rawTake2Tx, take2Proof) = wire(&take2);
        let unhappy = IGateway::finishWithdrawUnhappyPathCall {
            graphId: FixedBytes::from([7; 16]),
            rawTake2Tx,
            take2Proof,
        };
        let mut calls = vec![
            pegin.abi_encode(),
            post(7, data),
            proceed(7, &bytes(&self.kickoff)),
            take(7, take1),
            unhappy.abi_encode(),
            post(8, self.twin),
            proceed(8, &bytes(&self.twin_kickoff)),
            take(8, &bytes(&self.twin_take1)),
        ];
        let (start, start_proof) = wire(&bytes(&self.challenge));
        for (kind, index, finish) in &self.disputes {
            let (rawChallengeFinishTx, challengeFinishTxProof) = wire(&bytes(finish));
            calls.push(
                IGateway::finishWithdrawDisprovedCall {
                    graphId: FixedBytes::from([7; 16]),
                    disproveTxType: IGateway::DisproveTxType::try_from(*kind).unwrap(),
                    txnIndex: U256::from(*index),
                    rawChallengeStartTx: start.clone(),
                    challengeStartTxProof: start_proof.clone(),
                    rawChallengeFinishTx,
                    challengeFinishTxProof,
                }
                .abi_encode(),
            );
        }
        calls.iter().map(hex::encode).collect()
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
