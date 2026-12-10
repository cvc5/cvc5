; REQUIRES: unrestricted-mode
(set-logic HO_ALL)
(set-info :status unsat)
(declare-const A (Bag (Tuple Int Int Int)))
(assert (not (= ((_ table.project 0) ((_ table.project 0 1) A)) ((_ table.project 0) A))))
(check-sat)
