// SPDX-License-Identifier: MIT
pragma solidity ^0.8.28;

import {Replay} from "./Replay.sol";
import {GatewayUpgradeable} from "../src/Gateway.sol";
import {IGateway} from "../src/interfaces/IGateway.sol";
import {BitvmTxParser as Parser} from "../src/libraries/BitvmTxParser.sol";
import {MerkleProof} from "../src/libraries/MerkleProof.sol";

/// One isolated rejection per previously unobserved projected guard outcome.
/// The concrete subclass provides the pinned calldata and compiler layout.
abstract contract Guards is Replay {
    uint256 internal withdrawalSlot;
    uint256 internal txidOffset;

    function snapshot(bytes16 instance, bytes16 graph) private view returns (bytes32) {
        (IGateway.WithdrawStatus status, bytes32 txid, address op, bytes16 id, uint256 lock, uint256 height) =
            gateway.withdrawDataMap(graph);
        bytes32 withdrawal = keccak256(abi.encode(status, txid, op, id, lock, height));
        return keccak256(
            abi.encode(
                gateway.getPeginData(instance),
                gateway.getGraphIdsByInstanceId(instance),
                gateway.getGraphData(graph),
                withdrawal,
                pegBTC.totalSupply(),
                pegBTC.balanceOf(address(gateway)),
                pegBTC.balanceOf(operator)
            )
        );
    }

    function unchanged(bytes16 instance, bytes16 graph, address from, bytes memory data, bytes4 expected) private {
        bytes32 beforeCall = snapshot(instance, graph);
        reject(from, data, expected);
        assertEq(snapshot(instance, graph), beforeCall, "state changed on rejection");
    }

    function test_postPeginData_1() external {
        // The supplied transaction names INSTANCE. Request a different pending instance.
        uint64[3] memory fees;
        accept(
            address(0xD),
            abi.encodeCall(
                GatewayUpgradeable.postPeginRequest,
                (OTHER, AMOUNT, fees, address(0xD), new IGateway.Utxo[](0), bytes32(0), "", "")
            )
        );
        (, Parser.BitcoinTx memory raw, MerkleProof.BitcoinTxProof memory proof,) =
            abi.decode(tail(calls[0]), (bytes16, Parser.BitcoinTx, MerkleProof.BitcoinTxProof, bytes[]));
        bytes[] memory sigs = sign(gateway.getPostPeginDigest(OTHER, Parser._computeTxid(raw)));
        bytes memory data = abi.encodeCall(GatewayUpgradeable.postPeginData, (OTHER, raw, proof, sigs));
        unchanged(OTHER, GRAPH, member, data, IGateway.InstanceMismatch.selector);
    }

    function test_postPeginData_2() external {
        accept(address(0xD), requestCall());
        accept(member, answerCall());
        vm.roll(block.number + gateway.responseWindowBlocks() + 1);
        // No header has been recorded in the light client.
        unchanged(INSTANCE, GRAPH, member, peginCall(), IGateway.InvalidHeader.selector);
    }

    function test_postGraphData_0() external {
        open();
        unchanged(INSTANCE, GRAPH, member, postCall(1, GRAPH), IGateway.GraphAlreadyPosted.selector);
    }

    function test_postGraphData_1() external {
        open();
        Post memory p = decodePost(calls[1]);
        p.data.peginTxid = p.data.kickoffTxid;
        bytes[] memory sigs = sign(gateway.getPostGraphDigest(INSTANCE, OTHER, p.data));
        bytes memory data = abi.encodeCall(GatewayUpgradeable.postGraphData, (INSTANCE, OTHER, p.data, sigs));
        unchanged(INSTANCE, OTHER, member, data, IGateway.GraphPeginTxidMismatch.selector);
    }

    function test_initWithdraw_2() external {
        open();
        unchanged(INSTANCE, OTHER, operator, initCall(OTHER), IGateway.GraphPeginTxidMismatch.selector);
    }

    function test_proceedWithdraw_1() external {
        open();
        accept(operator, initCall(GRAPH));
        // Synthetic pre-state only. Keep the initialized status and invalidate
        // the stored withdrawal reference at its solc-reported position.
        bytes32 base = keccak256(abi.encode(GRAPH, withdrawalSlot));
        bytes32 slot = bytes32(uint256(base) + txidOffset);
        assertEq(vm.load(address(gateway), slot), gateway.getGraphData(GRAPH).peginTxid);
        vm.store(address(gateway), slot, bytes32(0));
        (IGateway.WithdrawStatus status, bytes32 txid,,,,) = gateway.withdrawDataMap(GRAPH);
        assertEq(uint8(status), uint8(IGateway.WithdrawStatus.Initialized));
        assertEq(txid, bytes32(0));
        unchanged(INSTANCE, GRAPH, member, calls[2], IGateway.GraphPeginTxidMismatch.selector);
    }

    function test_proceedWithdraw_2() external {
        open();
        accept(operator, initCall(GRAPH));
        // A recorded Take1 transaction has a different identifier from the kickoff.
        (, Parser.BitcoinTx memory raw, MerkleProof.BitcoinTxProof memory proof) =
            abi.decode(tail(calls[3]), (bytes16, Parser.BitcoinTx, MerkleProof.BitcoinTxProof));
        bytes memory data = abi.encodeCall(GatewayUpgradeable.proceedWithdraw, (GRAPH, raw, proof));
        unchanged(INSTANCE, GRAPH, member, data, IGateway.TxidMismatch.selector);
    }

    function test_proceedWithdraw_3() external {
        open();
        accept(operator, initCall(GRAPH));
        (, Parser.BitcoinTx memory raw, MerkleProof.BitcoinTxProof memory proof) =
            abi.decode(tail(calls[2]), (bytes16, Parser.BitcoinTx, MerkleProof.BitcoinTxProof));
        // Keep the kickoff transaction and select a height without a recorded header.
        proof.height = type(uint256).max;
        assertEq(headers.blockHash(proof.height), bytes32(0));
        bytes memory data = abi.encodeCall(GatewayUpgradeable.proceedWithdraw, (GRAPH, raw, proof));
        unchanged(INSTANCE, GRAPH, member, data, IGateway.InvalidHeader.selector);
    }
}
