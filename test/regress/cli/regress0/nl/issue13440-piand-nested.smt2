; REQUIRES: unrestricted-mode
; EXPECT: unsat
(set-logic QF_NIA)
(declare-const i Int)
(declare-const j Int)
(assert (<= 3 i 3))
(assert (<= 3 j 3))
(assert (> (piand i 3 (piand j 7 5)) 7))
(check-sat)
