; EXPECT: unsat
(set-logic QF_SLIA)
(declare-const x String)
(declare-const y String)
(assert (str.contains x y))
(assert (not (str.contains x (str.replace y "a" "b"))))
(assert (str.contains y (str.replace y "a" "b")))
(check-sat)
