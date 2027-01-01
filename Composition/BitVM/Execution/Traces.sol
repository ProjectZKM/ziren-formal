// SPDX-License-Identifier: MIT
pragma solidity ^0.8.28;

import {Replay} from "./Replay.sol";
import {LifecycleBase} from "./Lifecycle.t.sol";

abstract contract GatewayTrace is Replay {
    function execute(bytes memory trace) internal {
        recordProofs();
        for (uint256 at; at < trace.length; at += 4) {
            uint8 action = uint8(trace[at]);
            if (action == 2) vm.roll(block.number + gateway.responseWindowBlocks() + 1);
            (address from, bytes memory data) = entryCall(action);
            // The independent matrix uses a fresh second graph. Traces use one graph throughout.
            if (action == 3) data = postCall(1, GRAPH);
            (bool ok,) = send(from, data);
            string memory label = string.concat("step ", vm.toString(at / 4));
            assertEq(ok, trace[at + 1] == 0x01, string.concat(label, " success"));
            assertEq(withdrawStatus(GRAPH), uint8(trace[at + 2]), string.concat(label, " withdrawal"));
            assertEq(peginStatus(), uint8(trace[at + 3]), string.concat(label, " peg-in"));
        }
    }
}

abstract contract StakeTrace is LifecycleBase {
    function execute(bytes calldata trace) external {
        fund(OTHER, 120, type(uint256).max);
        for (uint256 at; at < trace.length; at += 40) {
            uint8 op = uint8(trace[at]);
            uint8 role = uint8(trace[at + 1]);
            address sender = role == 3 ? GATEWAY : role == 4 ? OTHER : address(0xCAFE);
            uint256 n = uint256(bytes32(trace[at + 2:at + 34]));
            bytes memory data;
            if (op == 0) data = abi.encodeCall(ledger.stake, (n));
            else if (op == 1) data = abi.encodeCall(ledger.unstake, (n));
            else if (op == 2) data = abi.encodeCall(ledger.lockStake, (OTHER, n));
            else if (op == 3) data = abi.encodeCall(ledger.unlockStake, (OTHER, n));
            else data = abi.encodeCall(ledger.slashStake, (OTHER, n));
            bool ok = call(sender, data);
            string memory label = string.concat("step ", vm.toString(at / 40));
            require(ok == (trace[at + 34] == 0x01), string.concat(label, " success"));
            require(ledger.stakeOf(OTHER) == uint8(trace[at + 35]), string.concat(label, " stake"));
            require(ledger.lockedStakeOf(OTHER) == uint8(trace[at + 36]), string.concat(label, " lock"));
            require(token.balanceOf(address(ledger)) == uint8(trace[at + 37]), string.concat(label, " custody"));
            require(token.balanceOf(OTHER) == uint8(trace[at + 38]), string.concat(label, " wallet"));
            require(token.balanceOf(GATEWAY) == uint8(trace[at + 39]), string.concat(label, " gateway"));
        }
    }
}
