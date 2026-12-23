; EXPECT: unsat
(set-logic QF_SLIA)
(declare-const x String)
(declare-const y String)
(assert (str.contains (str.++ (str.replace "ab" x "1") "0") (str.++ y "bA")))
(check-sat)
