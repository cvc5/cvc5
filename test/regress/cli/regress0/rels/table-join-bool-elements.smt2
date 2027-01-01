; REQUIRES: unrestricted-mode
; EXPECT: sat
(set-logic ALL)
(declare-fun S () (Set (Tuple Bool Bool)))
(assert (set.member (tuple true false false true) ((_ rel.table_join 1 0 0 1) S S)))
(check-sat)
