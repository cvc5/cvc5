; REQUIRES: unrestricted-mode
; EXPECT: unsat
(set-logic QF_UFDT)
(declare-sort U 0)
(declare-codatatypes ((S 0)) (((cons (hd U) (tl S)))))
(declare-const x S)
(declare-const y S)
(assert (= (tl x) x))
(assert (= (tl y) y))
(assert (= (hd x) (hd y)))
(assert (distinct x y))
(check-sat)
