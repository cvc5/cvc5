; Proof of STRINGS_N_ENDPOINT_EQ where the remainder must be stripped from the opposite end.
; COMMAND-LINE: --ee-mode=central
; EXPECT: unsat
(set-logic QF_SLIA)
(declare-fun x () String)
(assert (not (= x (str.replace x (str.replace "B" (str.replace x (str.replace x "A" "B") "B") "B") "B"))))
(check-sat)
