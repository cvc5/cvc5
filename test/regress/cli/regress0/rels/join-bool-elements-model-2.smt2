; REQUIRES: unrestricted-mode
; EXPECT: sat
(set-logic ALL)
(declare-fun R () (Set (Tuple Bool Bool)))
(declare-fun S () (Set (Tuple Bool Bool)))
(declare-fun T () (Set (Tuple Bool Bool)))
(assert (not (= T (rel.join S S))))
(assert (= (set.minus R S) (set.minus T R)))
(check-sat)
