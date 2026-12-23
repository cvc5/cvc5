; EXPECT: unsat
(set-logic QF_S)
(declare-const x String)
(declare-const y String)
(assert (not (= x y)))
(assert (not (str.< x y)))
(assert (not (str.< y x)))
(check-sat)
