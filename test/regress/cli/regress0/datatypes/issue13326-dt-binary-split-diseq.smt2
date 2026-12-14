; REQUIRES: unrestricted-mode
; COMMAND-LINE: --dt-binary-split
; EXPECT: unsat
(set-logic QF_DT)
(declare-datatype T ((A) (B) (C (c T))))
(declare-const x T)
(assert (not (= x A)))
(assert (not (= x B)))
(assert (not ((_ is C) x)))
(check-sat)
