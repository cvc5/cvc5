; EXPECT: unsat
(set-logic QF_SLIA)
(declare-const a String)
(assert (str.contains (str.replace_all a "a" "") "a"))
(check-sat)
