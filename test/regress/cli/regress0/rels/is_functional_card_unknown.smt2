; REQUIRES: unrestricted-mode
; EXPECT: unknown
(set-logic ALL)
(declare-fun R () (Set (Tuple Int Int)))
(declare-fun T () (Set (Tuple Int Bool)))
(assert (rel.is-functional R))
(assert (= (set.card T) 2))
(check-sat)
