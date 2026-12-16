; EXPECT: unsat
(set-logic QF_S)
(declare-const z String)
(assert (str.contains "abba" (str.++ z "ab")))
(assert (not (= "ab" (str.++ z "ab"))))
(check-sat)
