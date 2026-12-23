; EXPECT: unsat
(set-logic QF_UF)
(declare-const |!| Bool)
(assert |!|)
(assert (not |!|))
(check-sat)
