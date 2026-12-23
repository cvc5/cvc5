; COMMAND-LINE: --fmf-bound
; EXPECT: unsat
; The fixed set {x, x+10} for y depends on x.
(set-logic UFLIA)
(declare-fun P (Int) Bool)
(assert (forall ((x Int) (y Int))
  (or (< x 0) (> x 5) (and (not (= y x)) (not (= y (+ x 10)))) (P (+ x y)))))
(assert (not (P 6)))
(check-sat)
