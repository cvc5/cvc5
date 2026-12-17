; EXPECT: unsat
(set-logic QF_SLIA)
(assert (not (= (= "a" (str.from_code (+ 96 2))) false)))
(check-sat)
