; EXPECT: unsat
(set-logic QF_LIAFS)
(declare-const x Int)
(assert (= (as set.empty (Set Int)) (set.singleton x)))
(check-sat)
