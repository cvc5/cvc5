; EXPECT: unsat
(set-logic ALL)
(declare-fun P (Int Bool Int Int) Bool)
(assert (forall ((k Int) (t (Tuple Int Bool Int)) (m Int))
  (P ((_ tuple.select 0) t) ((_ tuple.select 1) t) ((_ tuple.select 2) t) m)))
(assert (not (P 3 true 4 5)))
(check-sat)
