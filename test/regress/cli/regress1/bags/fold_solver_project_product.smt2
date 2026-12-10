; REQUIRES: unrestricted-mode
(set-logic HO_ALL)
(set-info :status unsat)
(declare-const A (Bag (Tuple Int Int)))
(assert (not (= ((_ table.project 0 1) (table.product A (bag (tuple 7) 1))) A)))
(check-sat)
