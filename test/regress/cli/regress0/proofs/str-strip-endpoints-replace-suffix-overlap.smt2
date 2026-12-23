; EXPECT: unsat
(set-logic QF_S)
(declare-const y String)
(declare-const z String)
(assert (not (= (str.replace "abba" (str.++ z "ab") y) (str.++ (str.replace "ab" (str.++ z "ab") y) "ba"))))
(check-sat)
