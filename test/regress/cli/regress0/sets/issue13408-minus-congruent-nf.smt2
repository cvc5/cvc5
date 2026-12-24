; REQUIRES: unrestricted-mode
; EXPECT: sat
(set-logic ALL)
(declare-const A (Set Int))
(declare-const B (Set Int))
(declare-const D (Set Int))
(assert (or (= D A) (= D B)))
(assert (set.is_singleton (set.minus B D)))
(assert (not (= (set.minus B A) (as set.empty (Set Int)))))
(assert (<= (set.card B) 3))
(assert (set.member 0 A))
(check-sat)
