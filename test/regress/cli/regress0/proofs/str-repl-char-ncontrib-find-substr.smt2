; EXPECT: unsat
(set-logic QF_SLIA)
(declare-const x String)
(declare-const y String)
(assert (not (= (str.replace (str.++ x (str.substr x 1 2)) "a" y) (str.++ (str.replace x "a" y) (str.substr x 1 2)))))
(check-sat)
