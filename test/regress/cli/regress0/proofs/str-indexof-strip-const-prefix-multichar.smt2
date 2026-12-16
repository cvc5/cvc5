; EXPECT: unsat
(set-logic QF_SLIA)
(declare-const x String)
(assert (not (= (str.indexof (str.++ "12" x "ba") "ba" 0) (+ 2 (str.indexof (str.++ x "ba") "ba" 0)))))
(check-sat)
