; EXPECT: unsat
(set-logic QF_NRA)
(declare-const x Real)
(declare-const y Real)
(assert (<= 0.0 y 0.0))
(assert (= (/_total x y) 5.0))
(check-sat)
