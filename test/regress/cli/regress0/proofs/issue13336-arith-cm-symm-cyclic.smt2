; COMMAND-LINE: --incremental --produce-proofs --proof-check=eager
; EXPECT: unsat
(set-logic QF_NIRA)
(push 1)
(assert (< 0.0 3))
(pop 1)
(declare-fun x () Int)
(declare-fun y () Int)
(assert (> x y 0))
(assert (= (/ 3 (/ x y)) x))
(check-sat)
