; REQUIRES: unrestricted-mode
; EXPECT: unknown
(set-logic ALL)
(declare-const r (Relation Int Int))
(declare-const a (Relation Int))
(declare-const b (Relation Int))
(declare-const t (Relation Int Int))
(assert (= (rel.product a b) (set.union r t)))
(assert (>= (set.card r) 3))
(assert (= (set.card a) 1))
(assert (= (set.card b) 1))
(check-sat)
