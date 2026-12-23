; EXPECT: unsat
(set-logic QF_SLIA)
(declare-const x String)
(declare-const y String)
(assert (not (= (str.contains (str.++ "aab" x "bcc") (str.++ "ab" y "bc"))
                (str.contains (str.++ "ab" x "bc") (str.++ "ab" y "bc")))))
(check-sat)
