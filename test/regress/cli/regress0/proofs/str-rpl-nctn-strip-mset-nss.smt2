; EXPECT: unsat
(set-logic QF_SLIA)
(declare-const y String)
(declare-const z String)
(assert (not (= (str.replace (str.++ (str.replace y "1" "") "a") (str.++ y "b") z) (str.++ (str.replace y "1" "") "a"))))
(check-sat)
