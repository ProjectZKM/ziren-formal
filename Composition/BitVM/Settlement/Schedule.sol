// SPDX-License-Identifier: MIT
pragma solidity ^0.8.28;

import {Replay} from "./Replay.sol";

/// Emit raw poststates. Only the inputs are supplied by the test generator.
abstract contract Schedule is Replay {
    function play(bytes memory path) internal {
        recordProofs();
        for (uint256 i; i < path.length; ++i) {
            uint8 id = uint8(path[i]);
            if (id == 2) vm.roll(block.number + gateway.responseWindowBlocks() + 1);
            (address from, bytes memory data) = entryCall(id);
            if (id == 3) data = postCall(1, GRAPH);
            (bool ok,) = send(from, data);
            emit log_string(vm.toString(
                    abi.encode(
                        id,
                        ok,
                        withdrawStatus(GRAPH),
                        peginStatus(),
                        pegBTC.balanceOf(address(gateway)),
                        pegBTC.balanceOf(operator),
                        pegBTC.totalSupply(),
                        stakes.lockedStakeOf(operator),
                        stakes.stakeOf(operator),
                        stakeToken.balanceOf(address(stakes))
                    )
                ));
        }
    }
}
