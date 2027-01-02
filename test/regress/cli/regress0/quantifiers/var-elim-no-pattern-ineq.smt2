; EXPECT: unsat
(set-logic UFLIA)
(declare-fun P (Int) Bool)
(declare-fun g (Int) Int)
(assert (forall ((x Int) (y Int)) (! (or (>= x 0) (>= y 0) (P 0)) :no-pattern (g x))))
(assert (not (P 0)))
(check-sat)
