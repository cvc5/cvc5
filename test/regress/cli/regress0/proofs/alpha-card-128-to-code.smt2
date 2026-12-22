; COMMAND-LINE: --strings-alpha-card=128
; EXPECT: unsat
(set-logic QF_SLIA)
(declare-fun x () String)
(assert (= (str.len x) 1))
(assert (>= (str.to_code x) 128))
(check-sat)
