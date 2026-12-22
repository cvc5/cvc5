; EXPECT: unsat
(set-logic QF_UF)
(declare-const |-1| Bool)
(assert |-1|)
(assert (not |-1|))
(check-sat)
