-- Generated from the pinned native verifier by native_tape.rs.
module

public import Projects.Ziren.ZkmRecursionCircuit.Spec.Tape

@[expose] public section
namespace zkm_pcs.shard_level
open Spec.Ziren.Tape

def nativeCaller : Caller where
  key := [.commitment, .pc, .zero]
  steps := [.key, .publics, .shard]

def nativeOrder : Order where
  shard := [.prologue, .logup, .zerocheck, .opening]
  prologue := [.publics, .preceding, .main, .count, .chips]
  chip := [.height, .nameLength, .name]
  logup := [.work, .alpha, .betas, .nums, .dens, .point, .layers, .count, .openings]
  layer := [.mix, .rounds, .n₀, .n₁, .d₀, .d₁, .last]
  logupSide := [.prep, .main]
  zerocheck := [.folding, .batch, .mix, .rounds, .count, .openings]
  zeroSide := [.prep, .main]
  opening := [.columns, .outer, .claim, .inner, .samples]

end zkm_pcs.shard_level
