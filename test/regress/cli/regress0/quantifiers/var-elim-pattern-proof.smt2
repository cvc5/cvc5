; EXPECT: unsat
(set-logic UF)
(declare-sort U 0)
(declare-const a U)
(declare-fun f (U U) U)
(assert (forall ((x U) (y U))
  (! (not (= a x)) :pattern ((f x y)))))
(check-sat)
