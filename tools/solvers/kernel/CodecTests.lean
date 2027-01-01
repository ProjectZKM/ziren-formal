import Lib.SmtEval

open Lib.SmtCodec

def interpret (s : String) : Option Bool :=
  (read s.toList).bind (holds 20 (fun _ => 0))

-- The parser must retain the assumption and signed Euclidean quotient.
#guard interpret "(set-logic QF_LIA)(assert (= (div (- 7) 3) (- 3)))" == some true
#guard interpret "(set-logic QF_LIA)(assert (= (mod (- 7) 3) 2))" == some true
#guard interpret "(set-logic QF_LIA)(assert (= 1 2))(assert (= 1 1))" == some false
#guard interpret "(set-logic QF_LIA)(assert (= (div 1 0) 0))" == none
#guard interpret "(set-logic QF_LIA)(assert (= 1 1)" == none
#guard interpret "(set-logic QF_LIA)(assert (= 1 1)))" == none
#guard interpret "(set-logic QF_LIA)(push 1)" == none
#guard interpret "(set-logic QF_LIA)(assert (= |quoted| 1))" == none
#guard interpret "(set-logic QF_LIA)(assert (xor (= 0 0) (= 1 1)))" == some false
#guard interpret "(set-logic QF_LIA)(assert (= (let ((n 2)) (+ n 1)) 3))" == some true
#guard interpret "(set-logic QF_LIA)(define-fun succ ((n Int)) Int (+ n 1))(assert (= (succ 1) 2))" == some true
