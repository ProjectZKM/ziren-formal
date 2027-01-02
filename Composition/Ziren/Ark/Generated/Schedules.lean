module

public import Projects.Ziren.ZkmRecursionCircuit.Spec.Layout

/-!
# Generated: WHIR schedules of the pinned Ziren

Do not edit. `python3 tools/ark_schedules.py --write` regenerates this file by running
`tools/ark/dump_schedules.rs` against `zkm-pcs` at the pin with the default environment.
Ziren `bf38a7e3c4427674ecac294372bd715228900a91`, source digest `cee2eccc1707e912e1bba26c16432ad221d29b596b13497d9ae9f20f7a1795b8`.

```json
{"batch_pow": 14, "final_log": 6, "final_pow": 22, "final_queries": 33, "lsh": 21, "name": "core", "rounds": [{"fold": 3, "log_inv_rate": 4, "ood": 2, "pow": [0, 0, 0], "queries": 256, "query_pow": 22}, {"fold": 6, "log_inv_rate": 7, "ood": 2, "pow": [9, 8, 7, 6, 5, 4], "queries": 60, "query_pow": 22}, {"fold": 6, "log_inv_rate": 10, "ood": 2, "pow": [11, 10, 9, 8, 7, 6], "queries": 33, "query_pow": 22}], "start_ood": 0, "start_rate": 1}
{"batch_pow": 27, "final_log": 7, "final_pow": 26, "final_queries": 16, "lsh": 21, "name": "compress", "rounds": [{"fold": 2, "log_inv_rate": 8, "ood": 2, "pow": [15, 14], "queries": 45, "query_pow": 26}, {"fold": 4, "log_inv_rate": 11, "ood": 2, "pow": [20, 19, 18, 17], "queries": 28, "query_pow": 26}, {"fold": 4, "log_inv_rate": 14, "ood": 2, "pow": [24, 23, 22, 21], "queries": 20, "query_pow": 26}, {"fold": 4, "log_inv_rate": 17, "ood": 2, "pow": [27, 26, 25, 24], "queries": 16, "query_pow": 26}], "start_ood": 0, "start_rate": 5}
{"batch_pow": 14, "final_log": 6, "final_pow": 22, "final_queries": 29, "lsh": 21, "name": "shrink", "rounds": [{"fold": 3, "log_inv_rate": 5, "ood": 2, "pow": [0, 0, 0], "queries": 157, "query_pow": 22}, {"fold": 6, "log_inv_rate": 8, "ood": 2, "pow": [12, 11, 10, 9, 8, 7], "queries": 47, "query_pow": 22}, {"fold": 6, "log_inv_rate": 11, "ood": 2, "pow": [13, 12, 11, 10, 9, 8], "queries": 29, "query_pow": 22}], "start_ood": 0, "start_rate": 2}
```
-/

@[expose] public section
namespace Composition.Ziren.Ark.Generated

open Spec.Ziren.Whir

/-- The core schedule at log stacking height 21. -/
def core : Config where
  startOod := 0
  startRate := 1
  batchPow := 14
  rounds := [⟨3, [0, 0, 0], 22, 256, 2, 4⟩, ⟨6, [9, 8, 7, 6, 5, 4], 22, 60, 2, 7⟩, ⟨6, [11, 10, 9, 8, 7, 6], 22, 33, 2, 10⟩]
  finalQueries := 33
  finalPow := 22

/-- The final polynomial of the core schedule has this many variables. -/
def coreFinalLog : Nat := 6

/-- The log stacking height of the core schedule. -/
def coreHeight : Nat := 21

/-- The compress schedule at log stacking height 21. -/
def compress : Config where
  startOod := 0
  startRate := 5
  batchPow := 27
  rounds := [⟨2, [15, 14], 26, 45, 2, 8⟩, ⟨4, [20, 19, 18, 17], 26, 28, 2, 11⟩, ⟨4, [24, 23, 22, 21], 26, 20, 2, 14⟩, ⟨4, [27, 26, 25, 24], 26, 16, 2, 17⟩]
  finalQueries := 16
  finalPow := 26

/-- The final polynomial of the compress schedule has this many variables. -/
def compressFinalLog : Nat := 7

/-- The log stacking height of the compress schedule. -/
def compressHeight : Nat := 21

/-- The shrink schedule at log stacking height 21. -/
def shrink : Config where
  startOod := 0
  startRate := 2
  batchPow := 14
  rounds := [⟨3, [0, 0, 0], 22, 157, 2, 5⟩, ⟨6, [12, 11, 10, 9, 8, 7], 22, 47, 2, 8⟩, ⟨6, [13, 12, 11, 10, 9, 8], 22, 29, 2, 11⟩]
  finalQueries := 29
  finalPow := 22

/-- The final polynomial of the shrink schedule has this many variables. -/
def shrinkFinalLog : Nat := 6

/-- The log stacking height of the shrink schedule. -/
def shrinkHeight : Nat := 21

end Composition.Ziren.Ark.Generated
