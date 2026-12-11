; EXPECT: unsat
(set-logic QF_SLIA)
(declare-const a String)
(assert (str.prefixof "a" (str.replace_all "a" "a" (str.replace_all a "a" ""))))
(check-sat)
