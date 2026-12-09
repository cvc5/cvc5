; REQUIRES: unrestricted-mode
(set-logic HO_ALL)
(set-info :status unsat)
; SQL COUNT(*) with a nullable accumulator: count of a filter is at most the count
(declare-const A (Bag (Tuple (Nullable Int))))
(define-fun cnt ((x (Tuple (Nullable Int))) (y (Tuple (Nullable Int)))) (Tuple (Nullable Int))
  (tuple (nullable.some (+ (nullable.val ((_ tuple.select 0) y)) 1))))
(assert (> (nullable.val ((_ tuple.select 0) (bag.fold cnt (tuple (nullable.some 0)) (bag.filter (lambda ((t (Tuple (Nullable Int)))) (nullable.is_some ((_ tuple.select 0) t))) A))))
           (nullable.val ((_ tuple.select 0) (bag.fold cnt (tuple (nullable.some 0)) A)))))
(check-sat)
