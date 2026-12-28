; REQUIRES: unrestricted-mode
(set-logic HO_ALL)
(set-info :status unsat)
(declare-const A (Bag (Tuple Int Int)))
(declare-const B (Bag (Tuple Int Int)))
(assert (not (= (bag.setof ((_ table.project 0) (bag.union_disjoint A B)))
                (bag.setof (bag.union_disjoint ((_ table.project 0) A) ((_ table.project 0) B))))))
(check-sat)
