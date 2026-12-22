; REQUIRES: unrestricted-mode
; EXPECT: unknown
(set-logic ALL)
(declare-const r (Relation Int Int))
(assert (= (rel.join r r) (as set.empty (Relation Int Int))))
(assert (>= (set.card r) 4))
(check-sat)
