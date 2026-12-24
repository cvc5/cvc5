; REQUIRES: unrestricted-mode
(set-logic HO_ALL)
(set-info :status unsat)
(declare-const A (Bag (Tuple Int Int)))
(declare-const T (Bag (Tuple Int Int)))
; WHERE k IN (SELECT k FROM T WHERE v > 0)  ==  WHERE EXISTS (SELECT * FROM T WHERE T.k = A.k AND v > 0)
(assert (distinct
  (bag.filter (lambda ((u (Tuple Int Int))) (bag.member (tuple ((_ tuple.select 0) u))
      ((_ table.project 0) (bag.filter (lambda ((v (Tuple Int Int))) (> ((_ tuple.select 1) v) 0)) T)))) A)
  (bag.filter (lambda ((u (Tuple Int Int))) (not (= (bag.filter (lambda ((v (Tuple Int Int)))
      (and (= ((_ tuple.select 0) v) ((_ tuple.select 0) u)) (> ((_ tuple.select 1) v) 0))) T) (as bag.empty (Bag (Tuple Int Int)))))) A)))
(check-sat)
