; Prenexing a quantified formula whose body is a quantified formula and that has
; instantiation attributes.
; EXPECT: unsat
(set-logic UF)
(declare-sort U 0)
(declare-fun r (U U) Bool)
(declare-const u U)
(assert (forall ((x U)) (! (forall ((y U)) (r x y)) :qid q1)))
(assert (not (r u u)))
(check-sat)
