; REQUIRES: unrestricted-mode
; EXPECT: unsat
(set-logic QF_DT)
(declare-codatatypes ((S 0)) (((c (next S)))))
(declare-const x S)
(declare-const y S)
(assert (not (= x y)))
(check-sat)
