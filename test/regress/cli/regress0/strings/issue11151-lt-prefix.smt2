; EXPECT: unsat
(set-logic QF_S)
(declare-fun str0 () String)
(declare-fun str1 () String)
(declare-fun str2 () String)
(assert (str.< (str.++ str0 str1 str2) str0))
(check-sat)
