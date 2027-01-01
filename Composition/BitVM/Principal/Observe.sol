// SPDX-License-Identifier: MIT
pragma solidity ^0.8.28;

import {Replay} from "./Replay.sol";
import {BitvmTxParser as Parser} from "../src/libraries/BitvmTxParser.sol";
import {MerkleProof} from "../src/libraries/MerkleProof.sol";

/// Read token balances, collateral and Gateway storage without writing slots.
abstract contract Observe is Replay {
    function record(uint256 id, address user) private {
        (address from, bytes memory data) = entryCall(id);
        if (id == 2) vm.roll(block.number + gateway.responseWindowBlocks() + 1);
        if (id == 3) data = postCall(1, GRAPH);
        (bool ok,) = send(from, data);
        (, bytes32 source, address owner, bytes16 instance, uint256 amount,) = gateway.withdrawDataMap(GRAPH);
        bytes memory balances = abi.encode(
            id,
            ok,
            withdrawStatus(GRAPH),
            peginStatus(),
            pegBTC.balanceOf(user),
            pegBTC.balanceOf(address(gateway)),
            pegBTC.balanceOf(operator),
            pegBTC.totalSupply()
        );
        bytes memory holder = abi.encode(
            stakes.lockedStakeOf(operator),
            stakes.stakeOf(operator),
            stakeToken.balanceOf(address(stakes)),
            instance,
            source,
            owner,
            amount
        );
        emit log_string(vm.toString(bytes.concat(balances, holder)));
    }

    function play(uint256 take) internal {
        recordProofs();
        (, Parser.BitcoinTx memory raw,,) =
            abi.decode(tail(calls[0]), (bytes16, Parser.BitcoinTx, MerkleProof.BitcoinTxProof, bytes[]));
        (bytes32 source, uint64 amount, address user, bytes16 instance) = Parser._parsePegin(raw);
        Post memory posted = decodePost(calls[1]);
        emit log_string(vm.toString(
                abi.encode(
                    instance,
                    GRAPH,
                    source,
                    amount,
                    user,
                    operator,
                    posted.data.take1Txid,
                    posted.data.take2Txid,
                    pegBTC.decimals(),
                    pegBTC.balanceOf(operator),
                    pegBTC.totalSupply()
                )
            ));
        bytes memory prefix = hex"0001020304040505040606";
        for (uint256 i; i < prefix.length; ++i) {
            record(uint8(prefix[i]), user);
        }
        record(take, user);
        record(take, user);
    }
}
