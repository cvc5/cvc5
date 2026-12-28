; REQUIRES: unrestricted-mode
(set-logic HO_ALL)
(set-info :status unsat)
; COUNT(*) GROUP BY k over A union all A  ==  SUM(c) GROUP BY k over the counts of A, taken twice
(declare-const A (Bag (Tuple Int)))
(define-fun cnt ((x (Tuple Int)) (y (Tuple Int Int))) (Tuple Int Int)
  (tuple ((_ tuple.select 0) x) (+ ((_ tuple.select 1) y) 1)))
(define-fun sum ((x (Tuple Int Int)) (y (Tuple Int Int))) (Tuple Int Int)
  (tuple ((_ tuple.select 0) x) (+ ((_ tuple.select 1) y) ((_ tuple.select 1) x))))
(assert (not (= ((_ table.aggr 0) cnt (tuple 0 0) (bag.union_disjoint A A))
                (let ((C ((_ table.aggr 0) cnt (tuple 0 0) A)))
                  ((_ table.aggr 0) sum (tuple 0 0) (bag.union_disjoint C C))))))
(check-sat)
