; REQUIRES: unrestricted-mode
(set-logic HO_ALL)
(set-info :status unsat)
(declare-const A (Bag Int))
; COUNT(DISTINCT x) does not change if every row is duplicated
(assert (distinct (bag.card (bag.setof (bag.union_disjoint A A))) (bag.card (bag.setof A))))
(check-sat)
