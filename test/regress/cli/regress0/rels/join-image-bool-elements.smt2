; REQUIRES: unrestricted-mode
; EXPECT: sat
(set-logic ALL)
(set-option :sets-exp true)
(declare-fun S () (Set (Tuple Bool Bool)))
(declare-fun T () (Set (Tuple Bool Bool)))
(assert (not (set.subset (rel.join_image T 2) (rel.join_image S 1))))
(check-sat)
