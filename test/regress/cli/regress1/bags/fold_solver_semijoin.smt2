; REQUIRES: unrestricted-mode
(set-logic HO_ALL)
(set-info :status unsat)
(declare-const A (Bag (Tuple Int)))
(declare-const T (Bag (Tuple Int)))
(assert (= (bag.setof T) T))
; the rows of A that occur in the set T, written with a join and with a membership test
(assert (distinct
  ((_ table.project 0) (bag.filter (lambda ((t (Tuple Int Int))) (= ((_ tuple.select 0) t) ((_ tuple.select 1) t))) (table.product A T)))
  (bag.filter (lambda ((u (Tuple Int))) (bag.member u T)) A)))
(check-sat)
