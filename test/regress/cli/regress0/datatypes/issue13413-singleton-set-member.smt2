; REQUIRES: unrestricted-mode
; EXPECT: sat
(set-logic QF_ALL)
(declare-codatatypes ((S 0)) (((c (next S)))))
(declare-const x S)
(declare-const s (Set S))
(assert (set.member x s))
(check-sat)
