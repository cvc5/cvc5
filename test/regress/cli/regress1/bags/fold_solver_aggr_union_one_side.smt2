; REQUIRES: unrestricted-mode
(set-logic HO_ALL)
(set-info :status unsat)
; SUM(v) GROUP BY k over A  ==  SUM(s) GROUP BY k over the table of sums of A
(declare-const A (Bag (Tuple Int Int)))
(define-fun sum ((x (Tuple Int Int)) (y (Tuple Int Int))) (Tuple Int Int)
  (tuple ((_ tuple.select 0) x) (+ ((_ tuple.select 1) y) ((_ tuple.select 1) x))))
(assert (not (= ((_ table.aggr 0) sum (tuple 0 0) A)
                ((_ table.aggr 0) sum (tuple 0 0) ((_ table.aggr 0) sum (tuple 0 0) A)))))
(check-sat)
