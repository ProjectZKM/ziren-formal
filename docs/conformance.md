# Trace conformance

[Lib.Conformance](../Lib/Conformance.lean) compares an ordered plan and a separately supplied sequence of input and observation pairs. A view determines the commands in each atomic transaction and which fields are visible afterwards. Each next state comes from the executable model. Rejection restores the pre-transaction state.

1. `gap` finds the first unequal input, absent entry or extra entry, indexed from zero. Any plan mismatch returns `missing` before comparing outputs. An incomplete record cannot establish a discrepancy against that plan.
2. For an aligned log, `verify` checks admission at each pre-state. It returns `missing i` when evidence is insufficient, `differs i` for the first different observation, and `matched` on exhaustion.
3. `checked_run` proves input equality and a run of supported, observed transitions on a match. It requires an explicit proof that admission implies `Model.Supported` for every attempted command. This premise covers environmental facts such as external calls. An observable match alone cannot prove those facts, the authenticity of the log or equality of hidden state.

Run `make check-conformance-core` to check the five declarations and kernel examples, including rejection after a successful partial batch. The [Metis fixture](../Composition/Metis/ERC20/Conformance.lean) uses fixed synthetic observations. The successful sample matches. A doubled amount differs at 2. Missing evidence also stops at 2. Extending the plan reports the first absent event at 3. Swapping the first inputs reports 0.

Run `make check-conformance-history HISTORY=.work/bitvm-foundry.json` after [capturing local observations](../Composition/BitVM/History/README.md). The Python adapter binds the source, environment, input metadata and eight observation fields. The Lean runner checks the normalized command arguments and observations against the plan. An independent invocation of the prediction-only runner cross-checks the matched trace. The controls change a locked amount and remove a trailing call. These local proxy observations provide no evidence of production history.
