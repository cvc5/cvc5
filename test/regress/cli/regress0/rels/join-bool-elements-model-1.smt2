; REQUIRES: unrestricted-mode
; EXPECT: sat
(set-logic ALL)
(declare-fun R () (Set (Tuple Bool Bool)))
(declare-fun S () (Set (Tuple Bool Bool)))
(declare-fun T () (Set (Tuple Bool Bool)))
(assert (not (set.member (tuple true true) (rel.join (set.minus T S) R))))
(assert (not (set.subset T (rel.join S S))))
(check-sat)
