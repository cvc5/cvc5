; EXPECT: unsat
(set-logic UFLIA)
(declare-fun P (Int) Bool)
(declare-fun g (Int) Int)
(assert (forall ((x Int) (y Int) (z Int)) (! (=> (and (= x y) (= z 5)) (P z)) :pattern ((g x) (g y)))))
(assert (= (g 1) 0))
(assert (not (P 5)))
(check-sat)
