// SPDX-License-Identifier: MIT
pragma solidity ^0.8.28;

import {GatewayUpgradeable} from "../src/Gateway.sol";
import {IBitcoinSPV} from "../src/interfaces/IBitcoinSPV.sol";
import {ICommitteeManagement} from "../src/interfaces/ICommitteeManagement.sol";
import {IPegBTC} from "../src/interfaces/IPegBTC.sol";
import {BitvmTxParser as Parser} from "../src/libraries/BitvmTxParser.sol";
import {MerkleProof} from "../src/libraries/MerkleProof.sol";

/// The graph is already posted. Supply only the external dependencies and initial state.
contract Harness is GatewayUpgradeable {
    bytes32 private header;
    bool private transferred;

    function isCommitteeMember(address member) external view returns (bool) {
        return member == address(this);
    }

    function blockHash(uint256 height) external view returns (bytes32) {
        require(height == 42);
        return header;
    }

    function decimals() external pure returns (uint8) {
        return 8;
    }

    function transfer(address to, uint256 amount) external returns (bool) {
        require(!transferred && to == address(123) && amount == 7);
        transferred = true;
        return true;
    }

    function checkInput(Parser.BitcoinTx memory raw, uint256 index, bytes32 parent, uint256 slot) private pure {
        (bytes32 txid, uint32 vout) = Parser._parseInputOutpoint(raw, index);
        require(parent == txid && slot == vout, "outpoint");
    }

    function run(bytes calldata posted, bytes calldata data) external {
        require(bytes4(posted[:4]) == this.postGraphData.selector);
        (bytes16 instance, bytes16 graphId, GraphData memory g,) =
            abi.decode(posted[4:], (bytes16, bytes16, GraphData, bytes[]));
        require(bytes4(data[:4]) == this.finishWithdrawUnhappyPath.selector);
        (bytes16 id, Parser.BitcoinTx memory raw, MerkleProof.BitcoinTxProof memory proof) =
            abi.decode(data[4:], (bytes16, Parser.BitcoinTx, MerkleProof.BitcoinTxProof));
        require(Parser._computeTxid(raw) == g.take2Txid, "txid");
        checkInput(raw, 0, g.peginTxid, 0);
        checkInput(raw, 1, g.proverAssertTxid, g.verifierAssertTxids.length);
        checkInput(raw, 2, g.watchtowerChallengeInitTxid, 2 * g.watchtowerChallengeTimeoutTxids.length + 1);
        checkInput(raw, 3, g.kickoffTxid, 3);

        require(graphId == id, "graph ID");
        graphDataMap[id] = g;
        withdrawDataMap[id].instanceId = instance;
        withdrawDataMap[id].status = WithdrawStatus.Processing;
        withdrawDataMap[id].peginTxid = g.peginTxid;
        withdrawDataMap[id].operatorAddress = address(123);
        committeeManagement = ICommitteeManagement(address(this));
        bitcoinSPV = IBitcoinSPV(address(this));
        pegBTC = IPegBTC(address(this));
        minOperatorRewardSats = 7;
        header = Parser._hash256(proof.rawHeader);

        (bool ok,) = address(this).call(data);
        require(ok && transferred, "finalization");
        require(peginDataMap[instance].status == PeginStatus.Claimed);
        require(withdrawDataMap[id].status == WithdrawStatus.Complete);
    }
}
