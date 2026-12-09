; REQUIRES: unrestricted-mode
(set-logic HO_ALL)
(set-info :status unsat)
(declare-const A (Bag (Tuple Int Int)))
(assert (not (= (bag.union_disjoint
                  ((_ table.project 0) (bag.filter (lambda ((t (Tuple Int Int))) (> ((_ tuple.select 1) t) 5)) A))
                  ((_ table.project 0) (bag.filter (lambda ((t (Tuple Int Int))) (<= ((_ tuple.select 1) t) 5)) A)))
                ((_ table.project 0) A))))
(check-sat)
