; COMMAND-LINE: --proof-check=eager --check-proofs
; EXPECT: unsat
(set-logic QF_SLIA)
(declare-const x String)
(declare-const y String)
(declare-const n Int)
(assert (= (str.at x n) (str.++ y x)))
(assert (not (= y "")))
(check-sat)
