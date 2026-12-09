; REQUIRES: unrestricted-mode
(set-logic HO_ALL)
(set-info :status unsat)
; adding a constant column before or after a projection
(declare-const A (Bag (Tuple Int Int)))
(assert (not (= (bag.map (lambda ((t (Tuple Int Int))) (tuple 2 ((_ tuple.select 1) t))) A)
                (bag.map (lambda ((t (Tuple Int))) (tuple 2 ((_ tuple.select 0) t))) ((_ table.project 1) A)))))
(check-sat)
