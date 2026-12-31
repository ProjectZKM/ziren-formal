module

public import Composition.Ziren.ACFY24

open Spec.Ziren.Whir Composition.Ziren.ACFY24

namespace Formal
variable {E : Type}

public theorem whir_acfy24_shape {cfg : Config} {n : Nat} {p : ProofData E} {tr : Schedule E}
    {w : Parameters} (h : Loaded cfg n p tr w) :
    shape tr tr.layers tr.firstRate =
        configShape (zkm_recursion_circuit.whir.finalLog cfg n) cfg.finalQueries cfg.rounds
          cfg.startRate ∧
    (shape tr tr.layers tr.firstRate).Chained ∧ (shape tr tr.layers tr.firstRate).Fits ∧
    Positioned tr tr.layers tr.firstRate ∧
    ∀ first rest, cfg.rounds = first :: rest →
      (shape tr tr.layers tr.firstRate).word.rows = first.fold ∧
      (shape tr tr.layers tr.firstRate).word.rows +
        (shape tr tr.layers tr.firstRate).word.code = n ∧
      (shape tr tr.layers tr.firstRate).word.rows +
        (shape tr tr.layers tr.firstRate).word.folded = n + cfg.startRate ∧
      (shape tr tr.layers tr.firstRate).word.folded =
        zkm_recursion_circuit.whir.firstDomain cfg first n :=
  loaded_configShape h

public theorem koalabear_quintic_two_adicity :
    2 ^ 24 ∣ koalaBear ^ 5 - 1 ∧ ¬ 2 ^ 25 ∣ koalaBear ^ 5 - 1 :=
  quintic_two_adicity

end Formal
