// SPDX-License-Identifier: MIT
pragma solidity ^0.8.28;

import {Replay} from "./Replay.sol";

/// A local execution history. The harness has no access to Lean outputs.
abstract contract Capture is Replay {
    function implementationHash(address target) private view returns (bytes32) {
        bytes32 slot = bytes32(uint256(keccak256("eip1967.proxy.implementation")) - 1);
        address logic = address(uint160(uint256(vm.load(target, slot))));
        require(logic.code.length > 0);
        return logic.codehash;
    }

    function snapshot() private view returns (bytes memory) {
        return abi.encode(withdrawStatus(GRAPH), peginStatus(), stakes.stakeOf(operator),
            stakes.lockedStakeOf(operator), stakeToken.balanceOf(address(stakes)),
            stakeToken.balanceOf(operator), stakeToken.balanceOf(address(gateway)));
    }

    function invoke(uint256 id, uint256 amount) private {
        address target = address(gateway);
        address from;
        bytes memory data;
        if (id < 7) {
            if (id == 2) vm.roll(block.number + gateway.responseWindowBlocks() + 1);
            (from, data) = entryCall(id);
            if (id == 3) data = postCall(1, GRAPH);
        } else if (id == 7) {
            from = address(this);
            nonce++;
            bytes32 digest = gateway.getUnlockStakeDigestNonced(operator, amount, nonce);
            data = abi.encodeCall(gateway.unlockOperatorStake, (operator, amount, nonce, sign(digest)));
        } else {
            target = address(stakes);
            from = operator;
            if (id == 8) data = abi.encodeCall(stakes.unstake, (amount));
            else data = abi.encodeCall(stakes.lockStake, (operator, amount));
        }
        vm.prank(from);
        (bool ok,) = target.call(data);
        emit log_string(vm.toString(bytes.concat(
            abi.encode(block.number, id, amount, from, target, keccak256(data), ok), snapshot())));
    }

    function capture() internal {
        recordProofs();
        emit log_string(vm.toString(bytes.concat(
            abi.encode(block.chainid, address(gateway), implementationHash(address(gateway)),
                address(stakes), implementationHash(address(stakes)), operator,
                address(stakeToken), address(stakeToken).codehash), snapshot())));
        for (uint256 id; id <= 5; id++) invoke(id, 0);
        invoke(7, 100);
        invoke(8, 101);
        invoke(8, 40);
        invoke(9, 60);
        invoke(8, 1);
        invoke(4, 0);
        invoke(6, 0);
    }
}
