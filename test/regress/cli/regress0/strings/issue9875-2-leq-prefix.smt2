; EXPECT: unsat
(set-logic QF_SLIA)
(declare-const a String)
(declare-const b String)
(assert (str.<= (str.++ a (str.++ b "a")) a))
(check-sat)
