; COMMAND-LINE: --strings-alpha-card=100 --proof-check=eager
; EXPECT: unsat
(set-logic QF_SLIA)
(assert (= (str.from_code 100) "a"))
(check-sat)
