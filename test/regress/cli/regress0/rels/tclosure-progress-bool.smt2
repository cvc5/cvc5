; REQUIRES: unrestricted-mode
; EXPECT: unsat
; Over two elements, the closure is R union R.R. A closure member that is not
; in R must have a path through a middle element, not through (a, a) and (b, b).
(set-logic ALL)
(set-option :sets-exp true)
(declare-fun R () (Relation Bool Bool))
(assert (not (= (rel.tclosure R) (set.union R (rel.join R R)))))
(assert (set.member (tuple false) (rel.join_image (rel.tclosure R) 1)))
(check-sat)
