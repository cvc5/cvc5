; Alpha-equivalence proof where bodies differ by reordering of or, and and equality.
; EXPECT: unsat
(set-logic UF)
(declare-sort U 0)
(declare-fun g (U) U)
(declare-fun p (U) Bool)
(declare-fun q (U) Bool)
(declare-const a U)
(assert (forall ((y U)) (or (and (= y (g a)) (q y)) (p y))))
(assert (not (forall ((x U)) (or (p x) (and (q x) (= (g a) x))))))
(check-sat)
