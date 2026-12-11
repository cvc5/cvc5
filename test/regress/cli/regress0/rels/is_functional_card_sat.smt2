; REQUIRES: unrestricted-mode
; EXPECT: sat
(set-logic ALL)
(declare-fun R () (Set (Tuple Int Int)))
(declare-fun A () (Set Int))
(assert (rel.is-functional R))
(assert (= (set.card A) 2))
(check-sat)
