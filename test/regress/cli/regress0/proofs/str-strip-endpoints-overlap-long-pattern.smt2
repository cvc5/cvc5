; EXPECT: unsat
(set-logic QF_S)
(declare-const y String)
(assert (str.contains (str.++ "aa" y) "abb"))
(assert (not (str.contains (str.++ "a" y) "abb")))
(check-sat)
