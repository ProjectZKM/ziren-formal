// SPDX-License-Identifier: MIT
pragma solidity 0.8.28;

import {StakeManagement} from "../src/StakeManagement.sol";
import {PegBTC} from "../src/PegBTC.sol";
import {UpgradeableProxy} from "../src/UpgradeableProxy.sol";
import {Vm} from "forge-std/Vm.sol";

/// Local EVM only. Each property starts from a fresh proxy and a real token deposit.
contract StakeCheck {
    Vm constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));
    address constant GATEWAY = address(0x600C);
    address constant OTHER = address(0xBEEF);
    PegBTC private token;
    StakeManagement private ledger;

    function setUp() public {
        token = new PegBTC(address(this));
        StakeManagement logic = new StakeManagement();
        UpgradeableProxy proxy =
            new UpgradeableProxy(address(logic), address(this), abi.encodeCall(logic.initialize, (token, GATEWAY)));
        ledger = StakeManagement(address(proxy));
        assert(proxy.proxyAdmin() != GATEWAY && proxy.proxyAdmin() != OTHER);
    }

    function checkedCall(address target, bytes memory data) private {
        (bool ok,) = target.call(data);
        assert(ok);
    }

    function deposit(uint256 total, uint256 locked) private {
        checkedCall(address(token), abi.encodeCall(token.mint, (address(this), total)));
        checkedCall(address(token), abi.encodeCall(token.approve, (address(ledger), total)));
        checkedCall(address(ledger), abi.encodeCall(ledger.stake, (total)));
        checkedCall(address(ledger), abi.encodeCall(ledger.lockStake, (address(this), locked)));
        verifyState(total, locked);
    }

    function verifyState(uint256 total, uint256 locked) private view {
        assert(ledger.stakeOf(address(this)) == total);
        assert(ledger.lockedStakeOf(address(this)) == locked);
        assert(ledger.lockedStakeOf(OTHER) == 0);
        assert(token.balanceOf(address(ledger)) == total);
        assert(locked <= total);
    }

    // Taking the low 160 bits covers every address and every input word
    // passes the harness ABI decoder before reaching the actual stake checks.
    function check_lock(uint256 total, uint256 initial, uint256 amount, uint256 callerWord) public {
        address caller = address(uint160(callerWord));
        uint256 locked = initial > total ? total : initial;
        deposit(total, locked);
        vm.prank(caller);
        (bool ok,) = address(ledger).call(abi.encodeCall(ledger.lockStake, (address(this), amount)));
        bool accepted = (caller == address(this) || caller == GATEWAY) && amount <= total - locked;
        assert(ok == accepted);
        verifyState(total, accepted ? locked + amount : locked);
    }

    function check_unlock(uint256 total, uint256 initial, uint256 amount, uint256 callerWord) public {
        address caller = address(uint160(callerWord));
        uint256 locked = initial > total ? total : initial;
        deposit(total, locked);
        vm.prank(caller);
        (bool ok,) = address(ledger).call(abi.encodeCall(ledger.unlockStake, (address(this), amount)));
        bool accepted = caller == GATEWAY;
        assert(ok == accepted);
        uint256 remaining = amount >= locked ? 0 : locked - amount;
        verifyState(total, accepted ? remaining : locked);
    }

    function testFuzz_lock(uint256 total, uint256 initial, uint256 amount) public {
        for (uint8 i; i < 3; i++) {
            if (i > 0) setUp();
            check_lock(total, initial, amount, uint160(i == 0 ? address(this) : i == 1 ? GATEWAY : OTHER));
        }
    }

    function testFuzz_unlock(uint256 total, uint256 initial, uint256 amount) public {
        for (uint8 i; i < 3; i++) {
            if (i > 0) setUp();
            check_unlock(total, initial, amount, uint160(i == 0 ? address(this) : i == 1 ? GATEWAY : OTHER));
        }
    }
}
