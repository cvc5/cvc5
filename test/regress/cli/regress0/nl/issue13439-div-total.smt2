; EXPECT: unsat
(set-logic QF_NIA)
(declare-const x Int)
(declare-const y Int)
(assert (<= 0 y 0))
(assert (= (div_total x y) 5))
(check-sat)
