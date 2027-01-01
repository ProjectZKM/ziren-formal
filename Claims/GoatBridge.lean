import Claims.Gateway
import Composition.BitVM.Bridge
import Composition.BitVM.GatewaySpv

/-! The GOAT adapter for the shared bridge safety predicates. Storage bounds
count gateway events. Bitcoin-side statements require a ledger view. -/
open Composition.BitVM Composition.BitVM.Machine
open Lib.Bridge (Once Backed)
open BitVM.Graph BitVM.Timelocks
open BitVM.Circuits.Sha256 (Bytes sha256)
open BitVM.Circuits.Merkle (Collision)
open Composition.BitVM.Inclusion (Blocks Rooted Listed)

namespace Formal

variable {ι γ α : Type} [DecidableEq ι] [DecidableEq γ]
variable {W : World ι α} {s : State ι γ α} {ledger : List (Spend α)}

/-- Rewards are backed by burns. No instance can pay two graphs or both Take paths. -/
theorem goat_bridge_rewards (reach : Reachable W s) :
    Backed Event.burns Event.settles s.log ∧ Once Event.burns s.log ∧ Once Event.settles s.log ∧
    ∀ i g h p q, .settled i g p ∈ s.log → .settled i h q ∈ s.log → g = h ∧ p = q := by
  have bounds := Bridge.rewards (reachable_inv reach)
  exact ⟨bounds.backed, bounds.burns, bounds.rewards, fun _ _ _ _ _ => Bridge.same_reward bounds⟩

/-- Each reachable prefix whose latest event is a reward contains an earlier
burn for that instance. No amount or identity of the burn graph is inferred. -/
theorem goat_bridge_prior_burn (reach : Reachable W s) {i : ι} {g : γ} {p : Field}
    {earlier : List (Event ι γ)} (last : s.log = .settled i g p :: earlier) :
    ∃ h, .burned i h ∈ earlier :=
  Bridge.prior_burn (last ▸ Bridge.rewards (reachable_inv reach))

/-- Repeated initialization and cancellation are allowed. A pegBTC escrow
can account for at most one subsequent burn or refund in the aggregate. -/
theorem goat_bridge_escrow (reach : Reachable W s) (g : γ) :
    s.log.countP (Bridge.burn g) + s.log.countP (Bridge.refund g) ≤
      s.log.countP (Bridge.escrow g) := by
  rw [← Lib.Bridge.split_count Bridge.disjoint]
  exact Bridge.escrow_backed reach g

/-- The product execution includes StakeManagement calls and rollback.
The locked balance bound pertains to the stake token only. -/
theorem goat_bridge_observed {σ : Type} {env : Execution.Env σ} {i g operator : Nat}
    {src dst : Execution.State σ} {log : List (List Execution.Command × Execution.Observation)}
    (start : Execution.Valid env src)
    (run : Lib.StateMachine.Run (Bridge.Observed env i g operator) src log dst) :
    Bridge.Rewards dst.gateway.log ∧
    ∀ a, dst.stake.storage.lockedStakes a ≤ dst.stake.storage.stakes a ∧
      dst.stake.storage.stakes a < 2^256 :=
  Bridge.observed_history start run

/-- Graph finality is stronger than the storage-only instance reward bound. -/
theorem goat_bridge_distinct_bounds :
    ∃ (world : World Nat Nat) (state : State Nat Bool Nat),
      Reachable world state ∧ Bridge.Rewards state.log ∧ ¬ Once Event.closes state.log := by
  obtain ⟨world, state, g, reach, two⟩ := gateway_needs_ledger
  refine ⟨world, state, reach, Bridge.rewards (reachable_inv reach), fun once => ?_⟩
  have := once g
  omega

/-- Under a consistent ledger, every rewarded graph is bound to the unique
spend of its peg-in output. A dispute of that graph cannot also close it. -/
theorem goat_bridge_outcomes (reach : Reachable W s) (view : View W.digest W.parse W.accepted ledger)
    (graphs : Graphs W s ledger) :
    Once Event.closes s.log ∧ Bridge.Consumes s ledger ∧
    ∀ i g path, .settled i g path ∈ s.log → ∀ kind, .disproved g kind ∉ s.log := by
  have once := Bridge.outcomes reach view graphs
  exact ⟨once, Bridge.consumes reach view graphs, fun _ _ _ => Bridge.no_dispute once⟩

/-- A confirmed competing spend of connector D in either response window
excludes a Take2 reward on the same posted graph. -/
theorem goat_bridge_response {w v : Nat} {id : Tx w v → α} {g : γ}
    (reach : Reachable W s) (view : View W.digest W.parse W.accepted ledger)
    (graph : Disprove.OnGraph id (s.graph g)) (covers : Covers id ledger)
    (n : Network) (c : TimelockConfig) (valid : validate_timelock_config n c)
    (height : α → Nat)
    (csv : ∀ t ∈ ledger, t.txid = id .take2 →
      take2Height n c (height (id .operator_assert)) (height (id .watchtower_challenge_init))
        ≤ height t.txid)
    {response : Spend α} (mined : response ∈ ledger)
    (uses : (id .operator_assert, v) ∈ response.inputs)
    (timely : Bridge.Timely n c (height (id .operator_assert)) (height (id .watchtower_challenge_init))
      (height response.txid)) : ∀ i, .settled i g .take2Txid ∉ s.log :=
  Bridge.timely_excludes reach view graph covers n c valid height csv mined uses timely

/-- Instantiate the ledger argument with the existing Gateway SPV and parser
theorems, retaining their collision alternative and exact-depth requirement. -/
theorem goat_bridge_spv {world : World ι Bytes} {state : State ι γ Bytes}
    {chain : List (Spend Bytes)} {oracle : Nat → Bytes} {load : Bytes → Bytes} {blocks : Blocks}
    (reach : Reachable world state) (graphs : Graphs world state chain)
    (digest : world.digest = GatewaySpv.digest) (parse : world.parse = GatewaySpv.parse)
    (loads : Gateway.Spv.Loads load) (tracks : GatewaySpv.Tracks oracle (blocks.map Prod.fst))
    (rooted : Rooted blocks) (ser : GatewaySpv.Serialized chain)
    (own : ∀ x, world.accepted x → GatewaySpv.Exact oracle load blocks x)
    (confirmed finalized : Bytes → Prop)
    (depth : ∀ x, world.accepted x → Listed blocks x → confirmed x)
    (finality : ∀ x, confirmed x → finalized x) (single : Single chain)
    (named : ∀ x, finalized x → ∃ t ∈ chain, t.txid = x) :
    Collision sha256 ∨ (Once Event.closes state.log ∧ Bridge.Consumes state chain) := by
  by_cases nc : Collision sha256
  · exact .inl nc
  have view : View world.digest world.parse world.accepted chain := by
    rw [digest, parse]
    exact GatewaySpv.view loads tracks rooted nc ser own confirmed finalized depth finality single named
  obtain ⟨once, consumes, _⟩ := goat_bridge_outcomes reach view graphs
  exact .inr ⟨once, consumes⟩

/-- A final Take2 reward requires an earlier burn with a non-refunded escrow
on its own graph. It rules out a timely connector-D response, any dispute
closing the rewarded graph, and any Take1 reward for the same instance. -/
theorem goat_take2_history {w v : Nat} {id : Tx w v → α} {g : γ} {i : ι}
    {earlier : List (Event ι γ)}
    (reach : Reachable W s) (view : View W.digest W.parse W.accepted ledger)
    (graphs : Graphs W s ledger) (graph : Disprove.OnGraph id (s.graph g))
    (covers : Covers id ledger) (n : Network) (c : TimelockConfig)
    (valid : validate_timelock_config n c) (height : α → Nat)
    (csv : ∀ t ∈ ledger, t.txid = id .take2 →
      take2Height n c (height (id .operator_assert)) (height (id .watchtower_challenge_init))
        ≤ height t.txid)
    (last : s.log = .settled i g .take2Txid :: earlier) :
    (∃ h, .burned i h ∈ earlier ∧
      earlier.countP (Bridge.refund h) < earlier.countP (Bridge.escrow h)) ∧
    (∃ t ∈ ledger, t.txid = id .take2 ∧ ((s.pegin i).txid, 0) ∈ t.inputs ∧
      ∀ u ∈ ledger, ((s.pegin i).txid, 0) ∈ u.inputs → u = t) ∧
    (∀ h, .settled i h .take1Txid ∉ s.log) ∧
    (∀ kind, .disproved g kind ∉ s.log) ∧
    (∀ r ∈ ledger, (id .operator_assert, v) ∈ r.inputs →
      ¬ Bridge.Timely n c (height (id .operator_assert)) (height (id .watchtower_challenge_init))
        (height r.txid)) := by
  have paid : .settled i g .take2Txid ∈ s.log := last.symm ▸ List.mem_cons_self
  obtain ⟨_, consumes, exclusive⟩ := goat_bridge_outcomes reach view graphs
  obtain ⟨t, mined, txid, spentPeg, unique⟩ := consumes i g _ paid
  refine ⟨?_, ⟨t, mined, txid.trans (graph.field .take2Txid), spentPeg, unique⟩, ?_,
    exclusive i g _ paid, ?_⟩
  · obtain ⟨h, burned⟩ := goat_bridge_prior_burn reach last
    have budget := goat_bridge_escrow reach h
    rw [last] at budget
    simp [Bridge.burn, Bridge.refund, Bridge.escrow] at budget
    have positive : 0 < earlier.countP (Bridge.burn h) :=
      List.countP_pos_iff.mpr ⟨_, burned, by simp [Bridge.burn]⟩
    exact ⟨h, burned, by omega⟩
  · intro h other
    have impossible := (Bridge.same_reward (Bridge.rewards (reachable_inv reach)) paid other).2
    contradiction
  · intro r confirmed uses timely
    exact goat_bridge_response reach view graph covers n c valid height csv confirmed uses timely i paid

end Formal
