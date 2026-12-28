; REQUIRES: unrestricted-mode
(set-logic HO_ALL)
(set-info :status unsat)
; COUNT(*) GROUP BY k, then keep k = 5   ==   keep k = 5, then COUNT(*) GROUP BY k
(declare-const A (Bag (Tuple Int Int)))
(define-fun cnt ((x (Tuple Int Int)) (y (Tuple Int Int))) (Tuple Int Int)
  (tuple ((_ tuple.select 0) x) (+ ((_ tuple.select 1) y) 1)))
(assert (not (= (bag.filter (lambda ((t (Tuple Int Int))) (= ((_ tuple.select 0) t) 5)) ((_ table.aggr 0) cnt (tuple 0 0) A))
                ((_ table.aggr 0) cnt (tuple 0 0) (bag.filter (lambda ((t (Tuple Int Int))) (= ((_ tuple.select 0) t) 5)) A)))))
(check-sat)
