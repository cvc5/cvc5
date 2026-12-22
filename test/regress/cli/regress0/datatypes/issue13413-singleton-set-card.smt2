; REQUIRES: unrestricted-mode
; COMMAND-LINE: --sets-exp
; EXPECT: unsat
(set-logic ALL)
(declare-codatatypes ((S 0)) (((c (next S)))))
(declare-const s (Set S))
(assert (= (set.card s) 2))
(check-sat)
