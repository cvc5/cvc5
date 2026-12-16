; EXPECT: unsat
(set-logic QF_SLIA)
(declare-const x String)
(declare-const y String)
(declare-const z String)
(assert (not (= (str.contains (str.++ x y z) "b") (or (str.contains x "b") (str.contains y "b") (str.contains z "b")))))
(check-sat)
