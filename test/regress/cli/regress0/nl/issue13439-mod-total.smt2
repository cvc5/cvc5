; EXPECT: unsat
(set-logic QF_NIA)
(declare-const x Int)
(declare-const y Int)
(assert (<= 0 y 0))
(assert (or (not (= (mod_total x y) x)) (not (= (div_total x y) 0))))
(check-sat)
