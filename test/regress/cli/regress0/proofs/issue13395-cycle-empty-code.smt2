; COMMAND-LINE: --safe-mode=safe --check-proofs
; EXPECT: unsat
(set-logic QF_SLIA)
(declare-const n Int)
(assert (str.< (str.++ (str.from_code n) (str.from_code n)) (str.from_code n)))
(check-sat)
