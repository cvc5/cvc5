; EXPECT: unsat
(set-logic QF_SLIA)
(declare-const y String)
(declare-const z String)
(assert (not (= (str.replace (str.++ (str.at y 5) "aaa") "0A" z) (str.++ (str.at y 5) "aaa"))))
(check-sat)
