; EXPECT: unsat
(set-logic ALL)
(declare-fun P (Int Int Int) Bool)
(assert (forall ((t (Tuple Int (Tuple Int Int))))
  (P ((_ tuple.select 0) t)
     ((_ tuple.select 0) ((_ tuple.select 1) t))
     ((_ tuple.select 1) ((_ tuple.select 1) t)))))
(assert (not (P 3 4 5)))
(check-sat)
