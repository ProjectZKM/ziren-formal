// SPDX-License-Identifier: MIT
pragma solidity 0.8.28;

import {StakeManagement} from "../src/StakeManagement.sol";
import {PegBTC} from "../src/PegBTC.sol";
import {UpgradeableProxy} from "../src/UpgradeableProxy.sol";
import {IERC20} from "@openzeppelin/contracts/token/ERC20/IERC20.sol";
import {Vm} from "forge-std/Vm.sol";

/// Local EVM only. A deposit, a withdrawal or a slash against the actual proxy and token.
contract LifecycleBase {
    Vm constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));
    address constant GATEWAY = address(0x600C);
    address constant OTHER = address(0xBEEF);
    uint256 constant OTHER_TOTAL = 7;
    uint256 constant OTHER_LOCKED = 3;
    PegBTC internal token;
    StakeManagement internal ledger;
    address internal admin;

    function deploy(address stakeToken) internal returns (StakeManagement) {
        StakeManagement logic = new StakeManagement();
        UpgradeableProxy proxy = new UpgradeableProxy(
            address(logic), address(this), abi.encodeCall(logic.initialize, (IERC20(stakeToken), GATEWAY))
        );
        admin = proxy.proxyAdmin();
        return StakeManagement(address(proxy));
    }

    function setUp() public virtual {
        token = new PegBTC(address(this));
        ledger = deploy(address(token));
    }

    function call(address caller, bytes memory data) internal returns (bool ok) {
        vm.prank(caller);
        (ok,) = address(ledger).call(data);
    }

    function fund(address caller, uint256 amount, uint256 allowance) internal {
        token.mint(caller, amount);
        vm.prank(caller);
        token.approve(address(ledger), allowance);
    }

    function deposit(address operator, uint256 total, uint256 locked) internal {
        fund(operator, total, total);
        assert(call(operator, abi.encodeCall(ledger.stake, (total))));
        assert(call(operator, abi.encodeCall(ledger.lockStake, (operator, locked))));
    }

    function verify(address operator, uint256 total, uint256 locked) internal view {
        assert(ledger.stakeOf(operator) == total);
        assert(ledger.lockedStakeOf(operator) == locked);
        assert(locked <= total);
    }
}

contract LifecycleCheck is LifecycleBase {
    /// Two operators hold records. The caller may be either of them, the gateway or a stranger.
    /// The proxy denies its admin and the token rejects the zero address.
    function prepare(uint256 total, uint256 initial, uint256 callerWord)
        private
        returns (address caller, uint256 locked)
    {
        caller = address(uint160(callerWord));
        vm.assume(caller != address(0) && caller != address(ledger) && caller != admin);
        vm.assume(total <= type(uint256).max - OTHER_TOTAL);
        locked = initial > total ? total : initial;
        deposit(address(this), total, locked);
        deposit(OTHER, OTHER_TOTAL, OTHER_LOCKED);
    }

    function record(address who, uint256 total, uint256 locked) private view returns (uint256, uint256) {
        if (who == address(this)) return (total, locked);
        if (who == OTHER) return (OTHER_TOTAL, OTHER_LOCKED);
        return (0, 0);
    }

    function verifyOthers(address subject, uint256 total, uint256 locked) private view {
        if (subject != address(this)) verify(address(this), total, locked);
        if (subject != OTHER) verify(OTHER, OTHER_TOTAL, OTHER_LOCKED);
    }

    function check_stake(uint256 total, uint256 initial, uint256 amount, uint256 funds, uint256 allowance, uint256 word)
        public
    {
        (address caller, uint256 locked) = prepare(total, initial, word);
        vm.assume(funds <= type(uint256).max - OTHER_TOTAL - total);
        fund(caller, funds, allowance);
        (uint256 t, uint256 l) = record(caller, total, locked);
        bool ok = call(caller, abi.encodeCall(ledger.stake, (amount)));
        assert(ok == (amount <= funds && amount <= allowance));
        uint256 paid = ok ? amount : 0;
        verify(caller, t + paid, l);
        verifyOthers(caller, total, locked);
        assert(token.balanceOf(address(ledger)) == total + OTHER_TOTAL + paid);
        assert(token.balanceOf(caller) == funds - paid);
    }

    function check_unstake(uint256 total, uint256 initial, uint256 amount, uint256 word) public {
        (address caller, uint256 locked) = prepare(total, initial, word);
        (uint256 t, uint256 l) = record(caller, total, locked);
        bool ok = call(caller, abi.encodeCall(ledger.unstake, (amount)));
        assert(ok == (amount <= t - l));
        uint256 paid = ok ? amount : 0;
        verify(caller, t - paid, l);
        verifyOthers(caller, total, locked);
        assert(token.balanceOf(address(ledger)) == total + OTHER_TOTAL - paid);
        assert(token.balanceOf(caller) == paid);
    }

    function check_slash(uint256 total, uint256 initial, uint256 amount, uint256 word) public {
        (address caller, uint256 locked) = prepare(total, initial, word);
        bool ok = call(caller, abi.encodeCall(ledger.slashStake, (address(this), amount)));
        assert(ok == (caller == GATEWAY && amount <= total));
        uint256 paid = ok ? amount : 0;
        verify(address(this), total - paid, paid >= locked ? 0 : locked - paid);
        verify(OTHER, OTHER_TOTAL, OTHER_LOCKED);
        assert(token.balanceOf(address(ledger)) == total + OTHER_TOTAL - paid);
        assert(token.balanceOf(GATEWAY) == paid);
    }

    function role(uint256 i) private view returns (uint256) {
        address[4] memory callers = [address(this), OTHER, GATEWAY, address(0xCAFE)];
        return uint160(callers[i]);
    }

    function testFuzz_stake(uint256 total, uint256 initial, uint256 amount, uint256 funds, uint256 allowance) public {
        total %= type(uint256).max - OTHER_TOTAL;
        funds %= type(uint256).max - OTHER_TOTAL - total + 1;
        // Half of the cases request an amount within the funds.
        if (initial % 2 == 0) amount = funds == 0 ? 0 : amount % funds;
        for (uint256 i; i < 4; i++) {
            if (i > 0) setUp();
            check_stake(total, initial, amount, funds, allowance, role(i));
        }
    }

    function testFuzz_unstake(uint256 total, uint256 initial, uint256 amount) public {
        total %= type(uint256).max - OTHER_TOTAL;
        if (amount % 2 == 0) amount %= OTHER_TOTAL;
        for (uint256 i; i < 4; i++) {
            if (i > 0) setUp();
            check_unstake(total, initial, amount, role(i));
        }
    }

    function testFuzz_slash(uint256 total, uint256 initial, uint256 amount) public {
        total %= type(uint256).max - OTHER_TOTAL;
        if (amount % 2 == 0) amount = total == 0 ? 0 : amount % total;
        for (uint256 i; i < 4; i++) {
            if (i > 0) setUp();
            check_slash(total, initial, amount, role(i));
        }
    }
}

/// Call sequences are compared with a reference ledger after every call.
contract HistoryCheck is LifecycleBase {
    address[4] private actors = [address(0xA1), address(0xA2), address(0xA3), GATEWAY];
    uint256[4] private total;
    uint256[4] private locked;
    uint256[4] private wallet;

    function testFuzz_history(uint256[32] calldata words) public {
        for (uint256 i; i < 4; i++) {
            wallet[i] = 1000;
            fund(actors[i], 1000, type(uint256).max);
        }
        for (uint256 n; n < words.length; n++) {
            step(uint256(keccak256(abi.encode(words[n], n))));
            uint256 sum;
            for (uint256 i; i < 4; i++) {
                verify(actors[i], total[i], locked[i]);
                assert(token.balanceOf(actors[i]) == wallet[i]);
                sum += total[i];
            }
            assert(token.balanceOf(address(ledger)) == sum);
        }
    }

    function step(uint256 word) private {
        uint256 entry = word % 5;
        // The gateway makes about half of the calls, since it alone may unlock and slash.
        uint256 who = (word >> 8) % 7;
        if (who > 3) who = 3;
        uint256 op = (word >> 16) % 4;
        uint256 amount = (word >> 24) % 400;
        bytes memory data;
        bool accepted;
        if (entry == 0) {
            data = abi.encodeCall(ledger.stake, (amount));
            accepted = amount <= wallet[who];
            if (accepted) (total[who], wallet[who]) = (total[who] + amount, wallet[who] - amount);
        } else if (entry == 1) {
            data = abi.encodeCall(ledger.unstake, (amount));
            accepted = locked[who] + amount <= total[who];
            if (accepted) (total[who], wallet[who]) = (total[who] - amount, wallet[who] + amount);
        } else if (entry == 2) {
            data = abi.encodeCall(ledger.lockStake, (actors[op], amount));
            accepted = (who == op || who == 3) && locked[op] + amount <= total[op];
            if (accepted) locked[op] += amount;
        } else {
            accepted = who == 3 && (entry == 3 || amount <= total[op]);
            data = entry == 3
                ? abi.encodeCall(ledger.unlockStake, (actors[op], amount))
                : abi.encodeCall(ledger.slashStake, (actors[op], amount));
            if (accepted) {
                locked[op] = amount >= locked[op] ? 0 : locked[op] - amount;
                if (entry == 4) (total[op], wallet[3]) = (total[op] - amount, wallet[3] + amount);
            }
        }
        assert(call(actors[who], data) == accepted);
    }
}

/// Returns false without moving tokens once it is told to fail.
contract FalseToken is PegBTC {
    bool public broken;

    constructor() PegBTC(msg.sender) {}

    function fail() external {
        broken = true;
    }

    function transfer(address to, uint256 amount) public override returns (bool) {
        return !broken && super.transfer(to, amount);
    }

    function transferFrom(address from, address to, uint256 amount) public override returns (bool) {
        return !broken && super.transferFrom(from, to, amount);
    }
}

/// Keeps one unit of every pull. This violates the exact transfer assumption.
contract FeeToken is PegBTC {
    constructor() PegBTC(msg.sender) {}

    function transferFrom(address from, address to, uint256 amount) public override returns (bool) {
        super.transferFrom(from, to, amount);
        _burn(to, 1);
        return true;
    }
}

/// Calls the recipient after each transfer.
contract HookToken is PegBTC {
    constructor() PegBTC(msg.sender) {}

    function transfer(address to, uint256 amount) public override returns (bool) {
        super.transfer(to, amount);
        if (to.code.length > 0) Reenter(to).received();
        return true;
    }
}

contract Reenter {
    StakeManagement private immutable ledger;
    uint256 public attempts;
    uint256 public accepted;

    constructor(StakeManagement ledger_, IERC20 token) {
        ledger = ledger_;
        token.approve(address(ledger_), type(uint256).max);
    }

    function enter() external {
        ledger.stake(100);
        ledger.lockStake(address(this), 60);
        ledger.unstake(40);
    }

    function received() external {
        assert(ledger.lockedStakeOf(address(this)) <= ledger.stakeOf(address(this)));
        if (attempts++ > 0) return;
        (bool ok,) = address(ledger).call(abi.encodeCall(ledger.unstake, (1)));
        if (ok) accepted++;
    }
}

contract BoundaryCheck is LifecycleBase {
    function useToken(PegBTC other) private {
        token = other;
        ledger = deploy(address(other));
    }

    function sign(uint256 key, address operator) private view returns (bytes memory) {
        (, bytes32 r, bytes32 s) = vm.sign(key, ledger.getRegisterPubkeyDigest(operator));
        return abi.encodePacked(r, s);
    }

    function register(address who, bytes32 key, bytes1 prefix, bytes memory signature) private returns (bool) {
        return call(who, abi.encodeCall(ledger.registerPubkey, (key, prefix, signature)));
    }

    function testFuzz_registry(uint256 seed) public {
        uint256 secret = 1 + seed % (2 ** 128);
        bytes32 key = bytes32(vm.createWallet(secret).publicKeyX);
        deposit(OTHER, 10, 4);
        bytes memory good = sign(secret, OTHER);
        assert(!register(OTHER, key, 0x04, good));
        assert(!register(OTHER, key, 0x02, sign(secret, GATEWAY)));
        assert(!register(GATEWAY, key, 0x02, good));
        assert(!call(OTHER, abi.encodeCall(ledger.unregisterPubkey, ())));
        assert(register(OTHER, key, seed % 2 == 0 ? bytes1(0x02) : bytes1(0x03), good)
            || register(OTHER, key, seed % 2 == 0 ? bytes1(0x03) : bytes1(0x02), good));
        assert(ledger.addressToPubkey(OTHER) == key && ledger.pubkeyToAddress(key) == OTHER);
        // Both maps must be free, even with a valid signature.
        assert(!register(OTHER, key, 0x02, good) && !register(OTHER, key, 0x03, good));
        assert(!register(GATEWAY, key, 0x02, sign(secret, GATEWAY)));
        assert(!register(GATEWAY, key, 0x03, sign(secret, GATEWAY)));
        assert(!call(OTHER, abi.encodeCall(ledger.unregisterPubkey, ())));
        assert(call(GATEWAY, abi.encodeCall(ledger.unlockStake, (OTHER, 4))));
        assert(call(OTHER, abi.encodeCall(ledger.unregisterPubkey, ())));
        assert(ledger.addressToPubkey(OTHER) == 0 && ledger.pubkeyToAddress(key) == address(0));
        verify(OTHER, 10, 0);
    }

    function test_initialize_once() public {
        bytes memory data = abi.encodeCall(ledger.initialize, (token, OTHER));
        assert(!call(OTHER, data) && !call(GATEWAY, data));
        StakeManagement logic = new StakeManagement();
        (bool ok,) = address(logic).call(data);
        assert(!ok && ledger.gatewayAddress() == GATEWAY);
    }

    function test_false_token_reverts() public {
        FalseToken bad = new FalseToken();
        useToken(bad);
        deposit(OTHER, 10, 4);
        fund(OTHER, 5, 5);
        bad.fail();
        assert(!call(OTHER, abi.encodeCall(ledger.stake, (5))));
        assert(!call(OTHER, abi.encodeCall(ledger.unstake, (6))));
        assert(!call(GATEWAY, abi.encodeCall(ledger.slashStake, (OTHER, 5))));
        verify(OTHER, 10, 4);
        assert(token.balanceOf(address(ledger)) == 10);
    }

    /// The accounting result needs exact transfers. Here two records of 10 are backed by 18 units.
    function test_fee_token_breaks_coverage() public {
        useToken(new FeeToken());
        deposit(OTHER, 10, 0);
        deposit(address(this), 10, 0);
        verify(OTHER, 10, 0);
        verify(address(this), 10, 0);
        assert(token.balanceOf(address(ledger)) == 18);
        assert(call(OTHER, abi.encodeCall(ledger.unstake, (10))));
        assert(!call(address(this), abi.encodeCall(ledger.unstake, (10))));
    }

    /// The Lean token cannot reenter. The storage update precedes the transfer in the source.
    function test_reentrant_withdrawal() public {
        useToken(new HookToken());
        deposit(OTHER, 50, 0);
        Reenter operator = new Reenter(ledger, token);
        token.mint(address(operator), 100);
        operator.enter();
        assert(operator.attempts() == 1 && operator.accepted() == 0);
        verify(address(operator), 60, 60);
        assert(token.balanceOf(address(ledger)) == 110);
    }

    /// A slash consumes the lock first, so one slash can free the rest of the stake.
    function test_slash_frees_remainder() public {
        deposit(OTHER, 100, 60);
        assert(!call(OTHER, abi.encodeCall(ledger.unstake, (41))));
        assert(call(GATEWAY, abi.encodeCall(ledger.slashStake, (OTHER, 60))));
        verify(OTHER, 40, 0);
        assert(call(OTHER, abi.encodeCall(ledger.unstake, (40))));
        verify(OTHER, 0, 0);
    }
}
