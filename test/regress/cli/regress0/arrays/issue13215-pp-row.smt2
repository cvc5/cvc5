; EXPECT: unsat
(set-logic QF_ALIA)
(declare-const x Int)
(declare-const a (Array Int Int))
(assert (= (store a x 0) (store (store a 0 0) (select a 1) (- 1 (select a 1)))))
(assert (= (store a 1 x) (store a (select a 0) 1)))
(assert (distinct 0 (select a 1)))
(check-sat)
