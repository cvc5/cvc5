; COMMAND-LINE: --strings-alpha-card=128 --proof-check=eager
; EXPECT: unsat
(set-logic QF_SLIA)
(assert (not (= (str.from_code 128) "")))
(check-sat)
