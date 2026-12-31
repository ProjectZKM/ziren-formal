"""Source mutations for the lifecycle proofs. Each must fail in the named theorem."""
from copy import deepcopy

from extract import contract, one
from lifecycle import extract_lifecycle


def function(artifact, name):
    return one(contract(artifact)["nodes"], "FunctionDefinition", name)


def statements(artifact, name):
    return function(artifact, name)["body"]["statements"]


def drop(name, index):
    def edit(artifact):
        del statements(artifact, name)[index]
    return edit


def condition(statement):
    return statement["expression"]["arguments"][0]


def ignore_lock(artifact):
    guard = condition(statements(artifact, "unstake")[0])
    guard["leftExpression"] = guard["leftExpression"]["leftExpression"]


def pay_operator(artifact):
    body = statements(artifact, "slashStake")
    call = condition(body[4])
    call["arguments"][0] = deepcopy(body[-1]["eventCall"]["arguments"][0])


def credit_slash(artifact):
    statements(artifact, "slashStake")[3]["expression"]["operator"] = "+="


def keep_lock(artifact):
    branch = statements(artifact, "slashStake")[2]
    branch["trueBody"] = deepcopy(branch["falseBody"])


# Description, edit of the typed AST, theorem that must fail.
MUTATIONS = [
    ("stake without a token pull", drop("stake", 0), "stake_result"),
    ("stake without a credit", drop("stake", 1), "stake_result"),
    ("unstake of locked tokens", ignore_lock, "unstake_result"),
    ("unstake without a debit", drop("unstake", 1), "unstake_result"),
    ("lock above the stake", drop("lockStake", 1), "lockStake_result"),
    ("unlock by any caller", drop("unlockStake", 0), "unlockStake_result"),
    ("slash by any caller", drop("slashStake", 0), "slashStake_result"),
    ("slash that credits the operator", credit_slash, "slashStake_result"),
    ("slash that clears every lock", keep_lock, "slashStake_result"),
    ("slash paid to the operator", pay_operator, "slashStake_result"),
    ("registration of a used key", drop("registerPubkey", 1), "registerPubkey_result"),
    ("unregistration with a lock", drop("unregisterPubkey", 2), "unregisterPubkey_result"),
    ("zero gateway", drop("initialize", 1), "initialize_result"),
]


def new_entry(artifact):
    artifact["abi"].append({"type": "function", "name": "sweep", "stateMutability": "nonpayable"})


def receive_entry(artifact):
    artifact["abi"].append({"type": "receive", "stateMutability": "payable"})


def unguarded_initialize(artifact):
    function(artifact, "initialize")["modifiers"][0]["modifierName"]["name"] = "reinitializer"


def extra_modifier(artifact):
    function(artifact, "stake")["modifiers"] = deepcopy(function(artifact, "initialize")["modifiers"])


def unchecked(artifact):
    body = statements(artifact, "unstake")
    body[1] = {"nodeType": "UncheckedBlock", "src": body[1]["src"], "statements": [body[1]]}


def product(artifact):
    statements(artifact, "stake")[1]["expression"]["operator"] = "*="


def other_member(artifact):
    condition(statements(artifact, "unstake")[2])["expression"]["memberName"] = "approve"


def other_event(artifact):
    statements(artifact, "slashStake")[-1]["eventCall"]["expression"]["name"] = "StakeLocked"


def ignored_result(artifact):
    body = statements(artifact, "unstake")
    body[2]["expression"] = condition(body[2])


def shadowed(artifact):
    condition(statements(artifact, "stake")[0])["arguments"][2]["referencedDeclaration"] = 1


# Description, edit of the artifact, expected message.
REJECTED = [
    ("a new state-changing entry", new_entry, "Unexpected state-changing entries"),
    ("a receive function", receive_entry, "Unsupported ABI entries"),
    ("another initialization modifier", unguarded_initialize, "Unsupported ModifierInvocation"),
    ("an unexpected modifier", extra_modifier, "Unsupported FunctionDefinition"),
    ("an unchecked block", unchecked, "Unsupported statement"),
    ("a multiplicative update", product, "Unsupported update"),
    ("another token operation", other_member, "Unsupported MemberAccess"),
    ("an ignored token result", ignored_result, "Unsupported"),
    ("a different event", other_event, "Unsupported FunctionCall"),
    ("an unknown declaration", shadowed, "Unsupported Identifier"),
]


def mutated(artifact):
    """Yield the regenerated program for each mutation with the theorem it must break."""
    original = extract_lifecycle(artifact)
    for name, edit, theorem in MUTATIONS:
        copy = deepcopy(artifact)
        edit(copy)
        text = extract_lifecycle(copy)
        if text == original:
            raise SystemExit(f"The mutation '{name}' disappeared during extraction")
        yield name, text, theorem


def rejected(artifact):
    for name, edit, message in REJECTED:
        copy = deepcopy(artifact)
        edit(copy)
        try:
            extract_lifecycle(copy)
        except ValueError as exc:
            if message not in str(exc):
                raise SystemExit(f"Unexpected rejection of {name}. {exc}")
        else:
            raise SystemExit(f"The extractor accepted {name}")
    return len(REJECTED)
