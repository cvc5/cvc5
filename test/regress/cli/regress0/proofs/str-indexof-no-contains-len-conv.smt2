; EXPECT: unsat
(set-logic QF_SLIA)
(declare-const x String)
(declare-const y String)
(declare-const m Int)
(assert (not (= (str.indexof (str.rev y) (str.++ x "a" y) m) (- 1))))
(check-sat)
