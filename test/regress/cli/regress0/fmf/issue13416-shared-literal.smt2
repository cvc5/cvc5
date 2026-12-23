; REQUIRES: unrestricted-mode
; COMMAND-LINE: --fmf-bound --fmf-mbqi=fmc
; EXPECT: unsat
; A bound literal of one quantified formula is not a bound in another.
(set-logic UFLIA)
(declare-fun P (Int) Bool)
(declare-fun R (Int) Bool)
(assert (forall ((x Int)) (or (< x 0) (>= x 10) (P x))))
(assert (forall ((x Int)) (or (< x 0) (> x 20) (and (< x 10) (R x)))))
(check-sat)
