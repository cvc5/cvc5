; EXPECT: unsat
(set-logic QF_SLIA)
(assert (not (= (= (str.indexof "abcabc" "c" (+ 1 2)) 4) false)))
(check-sat)
