; EXPECT: unsat
(set-logic UFLIA)
(declare-fun P (Int) Bool)
(declare-fun g (Int) Int)
(assert (forall ((x Int) (y Int)) (! (or (not (= x 3)) (not (= y 3)) (P 0)) :pattern ((g x)))))
(assert (not (P 0)))
(check-sat)
