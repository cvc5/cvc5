; REQUIRES: unrestricted-mode
(set-logic HO_ALL)
(set-info :status unsat)
(declare-const A (Bag (Tuple Int Int)))
(assert (not (= ((_ table.project 0) (bag.filter (lambda ((t (Tuple Int Int))) (> ((_ tuple.select 0) t) 5)) A))
                (bag.filter (lambda ((t (Tuple Int))) (> ((_ tuple.select 0) t) 5)) ((_ table.project 0) A)))))
(check-sat)
