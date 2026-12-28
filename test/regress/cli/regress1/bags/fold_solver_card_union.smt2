; REQUIRES: unrestricted-mode
(set-logic HO_ALL)
(set-info :status unsat)
(declare-const A (Bag Int))
(declare-const B (Bag Int))
(assert (not (= (bag.card (bag.union_disjoint A B)) (+ (bag.card A) (bag.card B)))))
(check-sat)
