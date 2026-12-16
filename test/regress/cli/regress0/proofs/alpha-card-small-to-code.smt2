; COMMAND-LINE: --strings-alpha-card=100
; EXPECT: unsat
(set-logic QF_SLIA)
(declare-fun x () String)
(assert (= (str.len x) 1))
(assert (>= (str.to_code x) 100))
(check-sat)
