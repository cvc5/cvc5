; COMMAND-LINE: --fmf-bound
; EXPECT: unsat
; The range x..x+2 for y has constant width but depends on x.
(set-logic UFLIA)
(declare-fun P (Int) Bool)
(assert (forall ((x Int) (y Int)) (or (< x 3) (> x 4) (< y x) (> y (+ x 2)) (P y))))
(assert (not (P 5)))
(check-sat)
