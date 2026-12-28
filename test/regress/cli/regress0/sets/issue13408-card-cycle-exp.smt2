; REQUIRES: unrestricted-mode
; EXPECT: sat
(set-logic ALL)
(declare-const A (Set Int))
(declare-const B (Set Int))
(declare-const n Int)
(declare-const C (Set Int))
(declare-const x Int)
(declare-const y Int)
(assert (= (set.minus (set.minus A (ite (< 1 n) A B)) (set.singleton x)) A))
(assert (<= n (set.card A)))
(assert (not (= (set.minus A B) C)))
(assert (set.member y B))
(check-sat)
