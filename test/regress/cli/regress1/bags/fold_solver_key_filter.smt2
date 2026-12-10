; REQUIRES: unrestricted-mode
(set-logic HO_ALL)
(set-info :status unsat)
(declare-const A (Bag (Tuple Int Int)))
(assert (= (bag.setof ((_ table.project 0) A)) ((_ table.project 0) A)))
(assert (not (= (bag.setof ((_ table.project 0) (bag.filter (lambda ((t (Tuple Int Int))) (> ((_ tuple.select 1) t) 5)) A)))
                ((_ table.project 0) (bag.filter (lambda ((t (Tuple Int Int))) (> ((_ tuple.select 1) t) 5)) A)))))
(check-sat)
