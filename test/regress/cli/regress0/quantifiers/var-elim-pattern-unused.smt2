; EXPECT: unsat
(set-logic UFLIA)
(declare-fun P (Int) Bool)
(declare-fun g (Int) Int)
; eliminating y makes z unused, x is eliminated last since it is in the pattern
(assert (forall ((x Int) (y Int) (z Int)) (! (or (not (= x 4)) (not (= y (+ z 1))) (P x)) :pattern ((g x)))))
(assert (= (g 4) 0))
(assert (not (P 4)))
(check-sat)
