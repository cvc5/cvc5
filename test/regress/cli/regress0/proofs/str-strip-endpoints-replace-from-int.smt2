; EXPECT: unsat
(set-logic QF_SLIA)
(declare-const x String)
(declare-const y String)
(declare-const n Int)
(assert (not (= (str.replace (str.++ (str.from_int n) x) "ba" y) (str.++ (str.from_int n) (str.replace x "ba" y)))))
(check-sat)
