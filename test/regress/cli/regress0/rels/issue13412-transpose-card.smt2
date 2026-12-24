; REQUIRES: unrestricted-mode
; EXPECT: unknown
(set-logic ALL)
(declare-const r (Relation Int Int))
(declare-const s (Relation Int Int))
(declare-const t (Relation Int Int))
(assert (= (rel.transpose s) (set.union r t)))
(assert (>= (set.card r) 3))
(assert (= (set.card s) 1))
(check-sat)
